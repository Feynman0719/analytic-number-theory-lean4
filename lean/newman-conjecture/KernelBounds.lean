import NewmanDef
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

noncomputable section
open MeasureTheory Real Set
namespace Newman

private def weight (n : ℕ) : ℝ :=
  (2*π^2*(n:ℝ)^4 + 3*π*(n:ℝ)^2) * Real.exp (-(n:ℝ))

private theorem sum_weight : Summable weight := by
  have a := (Real.summable_pow_mul_exp_neg_nat_mul 4 zero_lt_one).mul_left (2*π^2)
  have b := (Real.summable_pow_mul_exp_neg_nat_mul 2 zero_lt_one).mul_left (3*π)
  apply (a.add b).congr
  intro n
  dsimp [weight]
  simp only [neg_mul, one_mul]
  ring

theorem mode_bound (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |mode n u| ≤ weight n * Real.exp (9*u - Real.exp (4*u)) := by
  by_cases hn : n = 0
  · simp [hn, mode, weight]
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hn2 : (n:ℝ) ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h1) (by positivity : 0 ≤ (n:ℝ))]
  have h4 : 1 ≤ Real.exp (4*u) := Real.one_le_exp (by positivity)
  have hh : (n:ℝ)^2 ≤ (n:ℝ)^2 * Real.exp (4*u) := le_mul_of_one_le_right (by positivity) h4
  have hh' : Real.exp (4*u) ≤ (n:ℝ)^2 * Real.exp (4*u) := le_mul_of_one_le_left (by positivity) (h1.trans hn2)
  have hex : Real.exp (-π * (n:ℝ)^2 * Real.exp (4*u)) ≤ Real.exp (-(n:ℝ)) * Real.exp (-Real.exp (4*u)) := by
    rw [← Real.exp_add, Real.exp_le_exp]
    nlinarith [mul_nonneg (show 0 ≤ π-2 by linarith [Real.pi_gt_three])
      (show 0 ≤ (n:ℝ)^2 * Real.exp (4*u) by positivity)]
  have he5 : Real.exp (5*u) ≤ Real.exp (9*u) := Real.exp_le_exp.mpr (by linarith)
  unfold mode weight
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ ((2*π^2*(n:ℝ)^4 + 3*π*(n:ℝ)^2)*Real.exp (9*u)) *
        (Real.exp (-(n:ℝ)) * Real.exp (-Real.exp (4*u))) := by
      apply mul_le_mul _ hex (by positivity) (by positivity)
      calc
        _ ≤ |2*π^2*(n:ℝ)^4*Real.exp (9*u)| + |3*π*(n:ℝ)^2*Real.exp (5*u)| := abs_sub _ _
        _ ≤ _ := by
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
          nlinarith [mul_le_mul_of_nonneg_left he5 (show 0 ≤ 3*π*(n:ℝ)^2 by positivity)]
    _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring

theorem measurable_phi : Measurable Phi := by
  unfold Phi
  apply Measurable.tsum
  intro n
  unfold mode
  fun_prop

theorem phi_bound {u : ℝ} (hu : 0 ≤ u) :
    |Phi u| ≤ (∑' n, weight n) * Real.exp (9*u - Real.exp (4*u)) := by
  rw [← Real.norm_eq_abs]
  apply (norm_tsum_le_tsum_norm (summable_mode u).norm).trans
  rw [← tsum_mul_right]
  exact (summable_mode u).norm.tsum_le_tsum (fun n => mode_bound n hu)
    (sum_weight.mul_right _)

theorem phi_envelope : ∃ C : ℝ, 1 ≤ C ∧ ∀ u : ℝ, 0 ≤ u →
    |Phi u| ≤ C * Real.exp (9*u - Real.exp (4*u)) := by
  refine ⟨max 1 (∑' n, weight n), le_max_left _ _, fun u hu => ?_⟩
  exact (phi_bound hu).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.exp_nonneg _))

theorem integrable_phi_exp (a : ℝ) :
    IntegrableOn (fun u => Phi u * Real.exp (a*u)) (Ioi 0) := by
  let W := ∑' n, weight n
  have hw : 0 ≤ W := tsum_nonneg (fun n => by unfold weight; positivity)
  let b := a+10
  apply ((integrableOn_exp_neg_Ioi 0).const_mul (W*Real.exp (b^2))).mono'
    ((measurable_phi.mul (by fun_prop)).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  have hu' : 0 ≤ u := le_of_lt hu
  change ‖Phi u * Real.exp (a*u)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    _ ≤ (W * Real.exp (9*u - Real.exp (4*u))) * Real.exp (a*u) :=
      mul_le_mul_of_nonneg_right (phi_bound hu') (by positivity)
    _ = W * Real.exp (9*u - Real.exp (4*u) + a*u) := by rw [Real.exp_add]; ring
    _ ≤ W * Real.exp (b^2 + -u) := by
      apply mul_le_mul_of_nonneg_left _ hw
      apply Real.exp_le_exp.mpr
      dsimp [b]
      nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ 4*u by positivity),
        sq_nonneg (a+10-u)]
    _ = _ := by rw [Real.exp_add]; ring

end Newman

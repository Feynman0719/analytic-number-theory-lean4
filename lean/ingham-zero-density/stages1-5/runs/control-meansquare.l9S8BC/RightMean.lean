import Blocks
import ZetaMajor
import Mathlib.NumberTheory.LSeries.Dirichlet
noncomputable section
set_option autoImplicit false
open Complex ArithmeticFunction Set Filter MeasureTheory
open scoped Topology LSeries.notation
namespace Ingham

def remainderK (X : ℕ) (s : ℂ) := riemannZeta s * mollifier X s - 1

private theorem cut_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun N : ℕ => cut N s) atTop (𝓝 (LSeries (fun n => (moebius n:ℂ)) s)) := by
  have series : LSeriesSummable (fun n => (moebius n:ℂ)) s := LSeriesSummable_moebius_iff.mpr hs
  have eq (N : ℕ) : cut N s = ∑ n ∈ Finset.range (N+1), LSeries.term (fun n => (moebius n:ℂ)) s n := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0<N+1)]
    simp only [LSeries.term_zero,zero_add,Finset.Ico_add_one_right_eq_Icc]
    apply Finset.sum_congr rfl
    intro n hn
    have hp := (Finset.mem_Icc.mp hn).1
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [LSeries.term_of_ne_zero (by omega), Complex.cpow_def_of_ne_zero hn',wave,Complex.natCast_log, neg_mul,Complex.exp_neg,div_eq_mul_inv]
  simp_rw [eq]
  exact series.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

private theorem cut_major (N : ℕ) {s : ℂ} (hs : 1 < s.re) : ‖cut N s‖ ≤ 1+1/(s.re-1) := by
  apply (norm_sum_le _ _).trans
  apply le_trans (Finset.sum_le_sum (g := fun n : ℕ => (n:ℝ)^(-s.re)) ?_) _
  · intro n hn
    rw [norm_mul,wave_norm (Finset.mem_Icc.mp hn).1]
    apply mul_le_of_le_one_left (by positivity)
    rw [Complex.norm_intCast]; exact_mod_cast abs_moebius_le_one
  · exact ((Real.summable_nat_rpow.mpr (by linarith : -s.re < -1)).sum_le_tsum _ (by intros; positivity)).trans (tsum_rpow_neg_le hs)

private theorem zeta_major {s : ℂ} (hs : 1 < s.re) : ‖riemannZeta s‖ ≤ 1+1/(s.re-1) := by
  rw [← LSeries_one_eq_riemannZeta hs]
  apply (norm_tsum_le_tsum_norm (LSeriesSummable_one_iff.mpr hs).norm).trans
  apply le_trans ((LSeriesSummable_one_iff.mpr hs).norm.tsum_le_tsum (g := fun n : ℕ => (n:ℝ)^(-s.re)) ?_ (Real.summable_nat_rpow.mpr (by linarith))) (tsum_rpow_neg_le hs)
  intro n
  by_cases hn : n=0
  · subst n; simp [Real.zero_rpow (by linarith : -s.re ≠ 0)]
  · simp [hn,Real.rpow_neg (Nat.cast_nonneg n),one_div,norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]

theorem remainder_mean : ∃ C : ℝ, 0 < C ∧ ∀ (X : ℕ) (η H V : ℝ), 0 < η → H ≤ V →
    (∫ t in H..V, ‖remainderK X ((1+η:ℝ)+t*I)‖^2) ≤
      (1+1/η)^2 * (((V-H)/(X+1)+C)/(1-(2:ℝ)^(-η))^2) := by
  obtain ⟨C,hC,hh⟩ := finite_tail_mean
  refine ⟨C,hC,?_⟩
  intro X η H V he hv
  let K := X+1
  let s := fun t : ℝ => ((1+η:ℝ):ℂ)+t*I
  let Z := 1+1/η
  have re (t : ℝ) : (s t).re = 1+η := by simp [s]
  have hz (t : ℝ) : 1 < (s t).re := by rw [re]; linarith
  let D := fun (j : ℕ) (t : ℝ) => cut (2^j*K) (s t) - cut K (s t)
  let limit := fun t : ℝ => LSeries (fun n => (moebius n:ℂ)) (s t) - cut K (s t)
  have conv (t : ℝ) : Tendsto (fun j => D j t) atTop (𝓝 (limit t)) := by
    apply Tendsto.sub_const
    apply (cut_tendsto (hz t)).comp
    apply tendsto_atTop_mono (f := fun j : ℕ => 2^j) (fun j => Nat.le_mul_of_pos_right _ (Nat.succ_pos X))
    exact tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have cont (j : ℕ) : Continuous (D j) := by unfold D cut wave s; fun_prop
  have integrate : Tendsto (fun j => ∫ t in H..V, ‖D j t‖^2) atTop (𝓝 (∫ t in H..V, ‖limit t‖^2)) := by
    simp only [intervalIntegral.integral_of_le hv]
    apply tendsto_integral_filter_of_norm_le_const
    · exact Eventually.of_forall fun j => ((cont j).norm.pow 2).aestronglyMeasurable
    · refine ⟨(Z+Z)^2,Eventually.of_forall fun j => Eventually.of_forall fun t => ?_⟩
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le ..).trans (add_le_add ?_ ?_))
      all_goals simpa [Z,re] using cut_major _ (hz t)
    · exact Eventually.of_forall fun t => (conv t).norm.pow 2
  have bound := le_of_tendsto_of_tendsto' integrate tendsto_const_nhds (fun j => hh K j (Nat.succ_pos X) η H V he hv)
  have eq (t : ℝ) : ‖remainderK X (s t)‖^2 = ‖riemannZeta (s t)‖^2 * ‖limit t‖^2 := by
    have inv := LSeries_one_mul_Lseries_moebius (hz t)
    rw [LSeries_one_eq_riemannZeta (hz t)] at inv
    change riemannZeta (s t) * LSeries (fun n => (moebius n : ℂ)) (s t) = 1 at inv
    rw [← mul_pow,← norm_mul, ← norm_neg (riemannZeta (s t)*limit t)]
    congr 2
    unfold remainderK limit
    rw [show cut K = mollifier X from cut_succ X, mul_sub,inv]; ring
  have analytic (t : ℝ) := analyticOn_riemannZeta (s t) (show s t ≠ 1 from fun h => by have := hz t; simp [h] at this)
  have cζ : Continuous (fun t => riemannZeta (s t)) := continuous_iff_continuousAt.mpr fun t =>
    (analytic t).continuousAt.comp (f := s) (by dsimp [s]; fun_prop)
  have clim : Continuous limit := by
    have fact (t : ℝ) : LSeries (fun n => (moebius n : ℂ)) (s t) = (riemannZeta (s t))⁻¹ := by
      apply (eq_inv_of_mul_eq_one_left ?_)
      simpa only [mul_comm, ← LSeries_one_eq_riemannZeta (hz t)] using LSeries_one_mul_Lseries_moebius (hz t)
    dsimp only [limit]
    simp_rw [fact]
    apply Continuous.sub (cζ.inv₀ (fun t => riemannZeta_ne_zero_of_one_le_re (hz t).le))
    dsimp [s,cut,wave]; fun_prop
  change (∫ t in H..V, ‖remainderK X (s t)‖^2) ≤ _
  simp_rw [eq]
  calc
    _ ≤ ∫ t in H..V, Z^2 * ‖limit t‖^2 := intervalIntegral.integral_mono_on hv
      (((cζ.norm.pow 2).mul (clim.norm.pow 2)).intervalIntegrable _ _)
      ((continuous_const.mul (clim.norm.pow 2)).intervalIntegrable _ _)
      (fun t _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [Z,re] using zeta_major (hz t)) 2) (sq_nonneg _))
    _ ≤ _ := by rw [intervalIntegral.integral_const_mul]; apply mul_le_mul_of_nonneg_left _ (sq_nonneg Z); simpa [K] using bound

#print axioms cut_tendsto
#print axioms cut_major
#print axioms zeta_major
end Ingham

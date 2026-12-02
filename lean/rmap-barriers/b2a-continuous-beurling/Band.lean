import PrimeDensity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
noncomputable section
open MeasureTheory Set Real
namespace B2
abbrev band := volume.restrict (Ioc beta 1)
lemma beta_le : beta ≤ 1 := by norm_num [beta]
lemma q_as_integral {t : ℝ} (ht : 0<t) : q t = ∫ u, Real.exp (u*t) ∂band := by
  have exp_tail (v : ℝ) : (∑' j : ℕ, v^(j+1)/((j+1).factorial:ℝ)) = Real.exp v - 1 := by
    have hh := (Real.summable_pow_div_factorial v).sum_add_tsum_nat_add 1
    simp at hh
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    linarith
  have hsum : q t * t = Real.exp t - Real.exp (beta*t) := by
    rw [q,← tsum_mul_right]
    calc
      _ = ∑' j : ℕ, (t^(j+1)/((j+1).factorial:ℝ) - (beta*t)^(j+1)/((j+1).factorial:ℝ)) :=
        tsum_congr fun j ↦ by rw [mul_pow]; unfold b; ring
      _ = _ := by
        rw [Summable.tsum_sub ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial t))
          ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial (beta*t))), exp_tail,exp_tail]; ring
  rw [← intervalIntegral.integral_of_le beta_le]
  have hd (u : ℝ) : HasDerivAt (fun u ↦ Real.exp (u*t)/t) (Real.exp (u*t)) u := by
    convert (((hasDerivAt_id u).mul_const t).exp.div_const t) using 1 <;> simp [ht.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hd u) ((by fun_prop : Continuous (fun u : ℝ ↦ Real.exp (u*t))).intervalIntegrable _ _)]
  rw [one_mul]; field_simp; simpa [mul_comm] using hsum
lemma q_meas : Measurable q := by
  unfold q; exact Measurable.tsum (fun _ ↦ by fun_prop)
lemma q_positive {t : ℝ} (ht : 0≤t) : 0 ≤ q t := tsum_nonneg fun j ↦ mul_nonneg (b_nn j) (pow_nonneg ht j)
end B2

import MR5Frequency
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

noncomputable section
set_option autoImplicit false
open Filter Set MeasureTheory
namespace MR2016

/-- The 1/T decay in the Parseval budget is summable on all dyadic shells. -/
lemma dyadic_tail_integral {U H : ℝ} (up : 0<U) (hn : 0≤H) (q : ℝ → ℝ)
    (qc : Continuous q) (tail : ∀ T : ℝ, U≤T → (∫ t in T..2*T,q t) ≤ H*U/T) :
    (∫ t in Ioi U,q t)≤2*H := by
  by_cases qi : IntegrableOn q (Ioi U)
  · let t := fun n : ℕ => 2^n*U
    have base (n : ℕ) : U≤t n := le_mul_of_one_le_left up.le (one_le_pow₀ (by norm_num))
    have sum (n : ℕ) : (∫ x in U..t n,q x)≤2*H*(1-1/(2:ℝ)^n) := by
      induction n with
      | zero => simp [t]
      | succ n ih =>
        have next : t (n+1)=2*t n := by dsimp [t]; ring
        rw [←intervalIntegral.integral_add_adjacent_intervals (b := t n) (qc.intervalIntegrable U (t n)) (qc.intervalIntegrable (t n) (t (n+1))),next]
        apply (add_le_add ih (tail (t n) (base n))).trans_eq
        dsimp [t]; rw [pow_succ]; field_simp; ring
    have lim : Tendsto t atTop atTop := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).atTop_mul_const up
    apply le_of_tendsto (intervalIntegral_tendsto_integral_Ioi U qi lim)
    exact Filter.Eventually.of_forall fun n => (sum n).trans (mul_le_of_le_one_right (by positivity) (sub_le_self 1 (by positivity)))
  · rw [integral_undef qi]; positivity

end MR2016

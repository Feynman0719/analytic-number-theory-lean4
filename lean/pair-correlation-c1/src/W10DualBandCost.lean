module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace W10DualBandCost
open MeasureTheory Set
open scoped ENNReal

/-- An open-band identity suffices in the presence of endpoint atoms since
the exterior sign is imposed on closed rays. -/
theorem cost_majorizes_pairing (ν : Measure ℝ) (w : ℝ → ℝ)
    (hi : Integrable w ν) (hout : ∀ x, 1 ≤ |x| → w x ≤ 0)
    (hband : ν.restrict (Ioo (-1) 1) =
      (Measure.dirac 0 + volume.withDensity (fun x : ℝ => ENNReal.ofReal |x|)).restrict (Ioo (-1) 1)) :
    (∫ x, w x ∂ν) ≤ w 0 + ∫ x in (-1:ℝ)..1, |x| * w x := by
  classical
  have he : (∫ x in (Ioo (-1:ℝ) 1)ᶜ, w x ∂ν) ≤ 0 := by
    apply setIntegral_nonpos measurableSet_Ioo.compl
    intro x hx
    apply hout
    by_contra! small
    exact hx (abs_lt.mp small)
  have hinside : Integrable w (ν.restrict (Ioo (-1) 1)) := hi.restrict
  rw [hband,Measure.restrict_add] at hinside
  rw [← integral_add_compl measurableSet_Ioo hi]
  apply (add_le_of_nonpos_right he).trans_eq
  rw [hband, Measure.restrict_add,
    integral_add_measure hinside.left_of_add_measure hinside.right_of_add_measure,
    setIntegral_dirac, ite_eq_left (by norm_num : (0:ℝ) ∈ Ioo (-1) 1),
    setIntegral_withDensity_eq_setIntegral_toReal_smul₀ (by fun_prop) (by simp) w measurableSet_Ioo,
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1), integral_Ioc_eq_integral_Ioo]
  simp only [ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul]
end W10DualBandCost

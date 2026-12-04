module

public import W10DualVertexBase
public import W10DualShiftedTent

@[expose] public section
namespace W10DualVertex
open MeasureTheory Real Set
open scoped ENNReal
noncomputable section

theorem base_cos (a v d w t : ℝ) (ha : 0 ≤ a) (hv : 0 ≤ v) (hd : 0 < d) :
    (∫ x : ℝ, cos (w*(t+x)) ∂base a v d) =
      (a + v*(d * sinc (w*d/2)^2))*cos (w*t) := by
  let f := fun x : ℝ => cos (w*(t+x))
  have Cf : Continuous f := by dsimp [f]; fun_prop
  have intf (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable f μ :=
    (integrable_const (μ:=μ) (1:ℝ)).mono' Cf.aestronglyMeasurable
      (ae_of_all _ (fun x => by simpa only [f, Real.norm_eq_abs] using abs_cos_le_one _))
  have : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac (0:ℝ)) :=
    (Measure.dirac (0:ℝ)).smul_finite ENNReal.ofReal_ne_top
  have := isFiniteMeasure_withDensity_ofReal (tent_int v d hd).hasFiniteIntegral
  change (∫ x, f x ∂base a v d) = _
  rw [base,integral_add_measure (intf _) (intf _), integral_smul_measure,integral_dirac,
      integral_withDensity_eq_integral_toReal_smul (by dsimp [tent]; fun_prop) (by simp) f]
  have hpos (x : ℝ) : 0 ≤ v * tent d x := mul_nonneg hv (le_max_left _ _)
  simp only [ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal (hpos _), smul_eq_mul]
  have ff : (∫ x, v*tent d x * f x) = v * ((d*sinc (w*d/2)^2)*cos (w*t)) := by
    simp_rw [mul_assoc v (tent d _) (f _)]
    rw [integral_const_mul]
    rw [← W10DualShiftedTent.cosine d w t hd, intervalIntegral.integral_of_le (by linarith)]
    congr 1
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
      change tent d x * f x = 0
      rw [off d hd x hx,zero_mul])).symm
  rw [ff]
  simp [f]
  ring
end
end W10DualVertex

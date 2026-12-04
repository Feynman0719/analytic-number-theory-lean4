module

public import W10CGLNormalizedForm
public import W10CGLSignProfile

public section

noncomputable section
namespace W10CGLWitness
set_option maxRecDepth 16384

theorem test_admissible : W10EPDensity.Admissible test :=
  test_admissible_of_signs (fun t ht => (W10CGL.Q_pos t ht).le) W10CGL.outer

/-- An explicit normalized member of the full class with the published CGL
matrix transform as its pointwise formula. -/
theorem normalized_witness :
    ∃ h : SchwartzMap ℝ ℝ, W10EPDensity.Admissible h ∧ h 0 = 1 ∧
      (∀ x : ℝ, h x = (FourierTransform.fourier W10CGL.matrixPrimal (x/W10CGL.radius)).re / W10CGL.Q 0) ∧
      W10EPDensity.cost h < 6604/5000 :=
  normalized_of_admissible test_admissible

theorem infimum_upper : W10EPInfimum.C₁ < 6604/5000 := by
  apply W10EPInfimum.upper_of_witness test test_admissible
  simpa only [test_origin,mul_one] using test_cost

end W10CGLWitness

#check W10CGLWitness.normalized_witness
#print axioms W10CGLWitness.normalized_witness
#check W10CGLWitness.infimum_upper
#print axioms W10CGLWitness.infimum_upper

module

public import W10CGLPhysicalIdentity

public section

noncomputable section
namespace W10CGLWitness
set_option maxRecDepth 8192
/-- An explicit normalized member of the full class with the published CGL
matrix transform as its pointwise formula. -/
theorem normalized_of_admissible (ha : W10EPDensity.Admissible test) :
    ∃ h : SchwartzMap ℝ ℝ, W10EPDensity.Admissible h ∧ h 0 = 1 ∧
      (∀ x : ℝ, h x = (FourierTransform.fourier W10CGL.matrixPrimal (x/W10CGL.radius)).re / W10CGL.Q 0) ∧
      W10EPDensity.cost h < 6604/5000 := by
  obtain ⟨h,heq,_⟩ := test_is_even_schwartz
  exact ⟨h, heq.symm ▸ ha, (congrFun heq 0).trans test_origin,
    fun x => (congrFun heq x).trans (physical_test x), heq.symm ▸ test_cost⟩

end W10CGLWitness

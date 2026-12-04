module

public import W10CGLWitness
public import W10CGLSchwartz

public section

noncomputable section
open MeasureTheory Real FourierTransform W10CGL
open scoped SchwartzMap
namespace W10CGLWitness
set_option maxRecDepth 8192

theorem scale_radius : Real.sqrt ((2*cutoff)/(2*π)) = radius := by
  rw [show (2*cutoff)/(2*π) = radius^2 by unfold cutoff; field_simp, Real.sqrt_sq radius_pos.le]

theorem physical_test (x : ℝ) :
    test x = (𝓕 matrixPrimal (x/radius)).re / Q 0 := by
  rw [test, inv_spectrum, scale_radius, fourier_originalMatrix]
  simp only [W10CGLNorm.wave,Qhalf,dual,Complex.ofReal_re]
  rw [show 2 * π * (x / radius)^2 / 2 = π * (x / radius)^2 by ring]

theorem frequency_test (u : ℝ) :
    W10EPFirstStage.hat test u = radius * (matrixPrimal (radius*u)).re / Q 0 := by
  rw [transform_test]
  simp only [W10CGL.spectrum,certifiedSpectrum,W8Cost.profile,costPoly,matrixPrimal,
    originalMatrix_to_gram,Complex.ofReal_re,scale_radius]
  change radius * ((cutoff - 2*cutoff*u^2/2) * P (2*cutoff*u^2/2) * exp (-(2*cutoff*u^2)/2)) / Q 0 =
    radius * ((cutoff-π*(radius*u)^2) * gramPoly (π*(radius*u)^2) * exp (-π*(radius*u)^2)) / Q 0
  rw [gramPoly_eq_P, show 2*cutoff*u^2/2 = π*(radius*u)^2 by unfold cutoff; ring,
    show -(2*cutoff*u^2)/2 = -π*(radius*u)^2 by unfold cutoff; ring]

theorem test_is_even_schwartz : ∃ h : 𝓢(ℝ,ℝ), (h:ℝ→ℝ) = test ∧ Function.Even (h:ℝ→ℝ) :=
  ⟨W10CGLSchwartz.physical,W10CGLSchwartz.physical_eq,W10CGLSchwartz.physical_even⟩

end W10CGLWitness

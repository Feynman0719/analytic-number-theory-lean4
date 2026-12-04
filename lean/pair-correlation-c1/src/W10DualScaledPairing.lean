module

public import W10DualPeriodization

@[expose] public section
namespace W10DualScaledPairing
open FourierTransform MeasureTheory
open scoped SchwartzMap Topology
noncomputable section

def scale (p : ℝ) (hp : 0 < p) (f : 𝓢(ℝ,ℂ)) : 𝓢(ℝ,ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((LinearEquiv.smulOfNeZero ℝ ℝ p hp.ne').toContinuousLinearEquiv) f

theorem scale_apply (p : ℝ) (hp : 0 < p) (f : 𝓢(ℝ,ℂ)) (x : ℝ) :
    scale p hp f x = f (p*x) := rfl

theorem fourier_scale (p : ℝ) (hp : 0 < p) (f : 𝓢(ℝ,ℂ)) (n : ℝ) :
    (𝓕 (scale p hp f)) n = (p⁻¹:ℝ) • ((𝓕 f) (n/p)) := by
  change 𝓕 (⇑(scale p hp f)) n = p⁻¹ • (𝓕 (⇑f) (n/p))
  rw [Real.fourier_real_eq, Real.fourier_real_eq]
  rw [← abs_of_pos (inv_pos.mpr hp), ← Measure.integral_comp_mul_left]
  apply integral_congr_ae
  filter_upwards with x
  simp only [scale_apply, show p*x*(n/p) = x*n by field_simp ]

theorem integrate_scaled_inverse (p : ℝ) (hp : 0 < p) (h : 𝓢(ℝ,ℂ))
    (cell : Measure ℝ) [IsFiniteMeasure cell] :
    (∫ x : ℝ, (∑' k : ℤ, (𝓕⁻ h) (p*(x+k))) ∂cell) =
    ∑' n : ℤ, h ((n:ℝ)/p) *
        ((p⁻¹:ℝ) • ∫ x : ℝ, _root_.fourier n (x : UnitAddCircle) ∂cell) := by
  change (∫ x : ℝ, (∑' k : ℤ, (scale p hp (𝓕⁻ h)) (x+k)) ∂cell) = _
  rw [W10DualPeriodization.integrate_periodization]
  apply tsum_congr
  intro n
  rw [fourier_scale, fourier_fourierInv_eq]
  simp only [Complex.real_smul]
  ring

end
end W10DualScaledPairing

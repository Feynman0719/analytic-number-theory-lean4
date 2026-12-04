module

public import W10DualCellUnfold
public import W10DualScaledPairing

@[expose] public section

namespace W10DualWholePairing
open MeasureTheory FourierTransform TopologicalSpace Set
open scoped SchwartzMap Topology
noncomputable section

/-- The actual normalized Fourier coefficient of a positive period-p cell.
The input cell is expressed in coordinates x=u/p. Its mass stays unscaled. -/
def coeff (p : ℝ) (c : Measure ℝ) (n : ℤ) : ℂ :=
  p⁻¹ • (∫ x, _root_.fourier n (x : UnitAddCircle) ∂c)

/-- Push all integer cell translates forward to physical frequency units. -/
def spectralMeasure (p : ℝ) (c : Measure ℝ) : Measure ℝ :=
  (W10DualCellUnfold.periodized c).map (fun x : ℝ => p*x)

theorem pairing (p : ℝ) (hp : 0 < p) (c : Measure ℝ) [IsFiniteMeasure c]
    (K : Compacts ℝ) (hc : ∀ᵐ x ∂c, x ∈ (K : Set ℝ)) (h : 𝓢(ℝ,ℂ)) :
    Integrable (𝓕⁻ h : 𝓢(ℝ,ℂ)) (spectralMeasure p c) ∧
    (∫ x, (𝓕⁻ h) x ∂spectralMeasure p c) =
      ∑' n : ℤ, h ((n:ℝ)/p) * coeff p c n := by
  have hm := (continuous_const.mul continuous_id : Continuous (fun x : ℝ => p*x)).aemeasurable (μ:=W10DualCellUnfold.periodized c)
  have hm' := (𝓕⁻ h : 𝓢(ℝ,ℂ)).continuous.aestronglyMeasurable (μ:=spectralMeasure p c)
  obtain ⟨hi,he⟩ := W10DualCellUnfold.unfold_integral c K hc (W10DualScaledPairing.scale p hp (𝓕⁻ h))
  refine ⟨(integrable_map_measure hm' hm).mpr hi,?_⟩
  apply (integral_map hm hm').trans
  exact he.trans (W10DualScaledPairing.integrate_scaled_inverse p hp h c)

end
end W10DualWholePairing

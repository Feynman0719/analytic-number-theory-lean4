module

public import W10DualRealPairing

@[expose] public section
namespace W10GridSchwartz
open W10DualRealPairing W10DualWholePairing MeasureTheory Set TopologicalSpace
open scoped SchwartzMap
noncomputable section

/-- A compact positive cell on a period, with genuine nonnegative Fourier coefficients
and the required restriction to the open unit band, bounds every admissible Schwartz test. -/
theorem lower (p : ℝ) (hp : 0<p) (c : Measure ℝ) [IsFiniteMeasure c]
    (K : Compacts ℝ) (hc : ∀ᵐ x ∂c, x ∈ (K:Set ℝ))
    (hn : ∀ n : ℤ, 0 ≤ (coeff p c n).re)
    (hband : (spectralMeasure p c).restrict (Ioo (-1) 1) =
      (Measure.dirac 0 + volume.withDensity (fun x : ℝ => ENNReal.ofReal |x|)).restrict (Ioo (-1) 1))
    (h : 𝓢(ℝ,ℝ)) (he : Function.Even (⇑h)) (hh : ∀ x, 0 ≤ h x)
    (hout : ∀ u : ℝ, 1 ≤ |u| → freq h u ≤ 0) :
    (coeff p c 0).re * h 0 ≤ freq h 0 + ∫ x in (-1:ℝ)..1, |x| * freq h x := by
  obtain ⟨hi,hs,heq⟩ := real_pairing p hp c K hc h he
  have h0 := hs.le_tsum (0 : ℤ) (fun n _ => mul_nonneg (hh _) (hn n))
  rw [← heq] at h0
  apply le_trans _ (W10DualBandCost.cost_majorizes_pairing _ _ hi hout hband)
  simpa only [Int.cast_zero,zero_div,mul_comm] using h0
end
end W10GridSchwartz

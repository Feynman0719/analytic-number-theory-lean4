module

public import W10DualWholePairing
public import W10DualBandCost

@[expose] public section
namespace W10DualRealPairing
open MeasureTheory FourierTransform Set TopologicalSpace
open scoped SchwartzMap
noncomputable section
open W10DualWholePairing

def freq (h : 𝓢(ℝ,ℝ)) (u : ℝ) := ((𝓕 (h.postcompCLM Complex.ofRealCLM)) u).re

theorem summable_samples (p : ℝ) (hp : 0 < p) (c : Measure ℝ) [IsFiniteMeasure c]
    (h : 𝓢(ℝ,ℂ)) : Summable (fun n : ℤ => h ((n:ℝ)/p) * coeff p c n) := by
  have s := W10DualPeriodization.samples_summable (W10DualScaledPairing.scale p⁻¹ (inv_pos.mpr hp) h)
  simp only [W10DualScaledPairing.scale_apply, inv_mul_eq_div] at s
  let M := ‖p⁻¹‖ * c.real univ
  have hM (n : ℤ) : ‖coeff p c n‖ ≤ M := by
    rw [coeff,norm_smul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have hh (x : ℝ) : ‖_root_.fourier n (x : UnitAddCircle)‖ = 1 :=
      (AddCircle.toCircle (n • (x : UnitAddCircle))).norm_coe
    simpa only [one_mul] using (norm_integral_le_of_norm_le_const (μ:=c)
      (ae_of_all _ (fun x => (hh x).le)))
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (fun n => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _)) (s.mul_right M)

theorem real_pairing (p : ℝ) (hp : 0 < p) (c : Measure ℝ) [IsFiniteMeasure c]
    (K : Compacts ℝ) (hc : ∀ᵐ x ∂c, x ∈ (K : Set ℝ)) (h : 𝓢(ℝ,ℝ)) (he : Function.Even (⇑h)) :
    Integrable (freq h) (spectralMeasure p c) ∧
    Summable (fun n : ℤ => h ((n:ℝ)/p) * (coeff p c n).re) ∧
    (∫ x, freq h x ∂spectralMeasure p c) = ∑' n : ℤ, h ((n:ℝ)/p) * (coeff p c n).re := by
  let H := h.postcompCLM Complex.ofRealCLM
  have dbl (x : ℝ) : (𝓕 (𝓕 H)) x = (h x : ℂ) := by
    have back : (𝓕⁻ (𝓕 H)) (-x) = H (-x) := by rw [fourierInv_fourier_eq]
    change (𝓕 (𝓕 H)) (- -x) = _ at back
    simpa only [neg_neg, H, show (h.postcompCLM Complex.ofRealCLM) (-x) = (h (-x):ℂ) from rfl, he x] using back
  obtain ⟨hi,eqn⟩ := pairing p hp c K hc (𝓕 (𝓕 H))
  rw [fourierInv_fourier_eq] at hi eqn
  have s := summable_samples p hp c (𝓕 (𝓕 H))
  simp only [dbl] at eqn s
  have sr := Complex.reCLM.hasSum s.hasSum
  simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul,sub_zero] at sr
  refine ⟨hi.re, sr.summable,?_⟩
  change (∫ x, ((𝓕 H) x).re ∂spectralMeasure p c) = _
  calc
    _ = (∫ x, (𝓕 H) x ∂spectralMeasure p c).re := integral_re hi
    _ = _ := by rw [eqn]; exact sr.tsum_eq.symm

end
end W10DualRealPairing

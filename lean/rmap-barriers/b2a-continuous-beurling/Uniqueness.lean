import Generated
noncomputable section
open MeasureTheory Set Complex
namespace B2
def tiltWeight (t : ℝ) := ENNReal.ofReal (Real.exp (-2*t))
def tilt (μ : Measure ℝ) := μ.withDensity tiltWeight
private lemma tilt_meas : Measurable tiltWeight := by unfold tiltWeight; fun_prop
private lemma tilt_finite {μ : Measure ℝ} (h : Integrable (kernel 2) μ) : IsFiniteMeasure (tilt μ) := by
  apply isFiniteMeasure_withDensity
  have hi : Integrable (fun t : ℝ ↦ Real.exp (-2*t)) μ := by simpa [kernel_norm] using h.norm
  rw [show tiltWeight = (fun t : ℝ ↦ ENNReal.ofReal (Real.exp (-2*t))) by rfl,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun t ↦ (Real.exp_pos _).le))]
  exact ENNReal.ofReal_ne_top
private lemma transform_tilt (μ : Measure ℝ) (y : ℝ) :
    charFun (tilt μ) y = lap μ (2-(y:ℂ)*I) := by
  rw [charFun_apply,tilt,integral_withDensity_eq_integral_toReal_smul tilt_meas (by simp [tiltWeight])]
  apply integral_congr_ae
  filter_upwards with t
  rw [tiltWeight,ENNReal.toReal_ofReal (Real.exp_pos _).le,Complex.real_smul,Complex.ofReal_exp,← Complex.exp_add]
  unfold kernel
  simp only [Real.inner_apply]; push_cast; ring_nf
private lemma undo_tilt (μ : Measure ℝ) : (tilt μ).withDensity (fun t ↦ ENNReal.ofReal (Real.exp (2*t))) = μ := by
  rw [tilt,← withDensity_mul μ tilt_meas (by fun_prop)]
  convert withDensity_one (μ := μ) using 2
  funext t
  simp only [Pi.mul_apply,tiltWeight,← ENNReal.ofReal_mul (Real.exp_pos _).le,← Real.exp_add]
  simp
theorem lap_unique {μ ν : Measure ℝ}
    (hm : Integrable (kernel 2) μ) (hn : Integrable (kernel 2) ν)
    (h : ∀ s : ℂ, 1<s.re → lap μ s = lap ν s) : μ=ν := by
  have := tilt_finite hm
  have := tilt_finite hn
  have he : tilt μ = tilt ν := Measure.ext_of_charFun (funext fun y ↦ by
    rw [transform_tilt,transform_tilt]; apply h; simp)
  rw [← undo_tilt μ,he,undo_tilt]
end B2

import TailGreen
open MeasureTheory Set Real
open scoped FourierTransform
noncomputable section
namespace PrimeTail

def wave (z t : ℝ) : ℂ := Complex.exp ((2*π*t*z : ℝ)*Complex.I)
theorem norm_wave (z t : ℝ) : ‖wave z t‖ = 1 := by simp [wave,Complex.norm_exp]

theorem inverse_pair (w : ℝ → ℝ) (z : ℝ) :
    𝓕⁻ (𝓕 (lift w)) z = ∫ t, wave z t * 𝓕 (lift w) t := by
  rw [Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul]
  congr 1
  funext t
  simp [wave,smul_eq_mul]

theorem wave_integrable {v : ℝ → ℂ} (hv : Integrable v) (z : ℝ) :
    Integrable (fun t => wave z t * v t) := by
  apply hv.norm.mono' (by
    have hc : Continuous (wave z) := by unfold wave; fun_prop
    exact hc.aestronglyMeasurable.mul hv.aestronglyMeasurable)
  filter_upwards with t
  simp [norm_wave]

theorem finite_pair {ι : Type*} (S : Finset ι) (z m : ι → ℝ) {w : ℝ → ℝ}
    (hw : Admissible w) :
    (∑ i ∈ S, (m i : ℂ)*w (z i)) =
      ∫ t, (∑ i ∈ S, (m i : ℂ)*wave (z i) t)*𝓕 (lift w) t := by
  simp_rw [Finset.sum_mul,mul_assoc]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [integral_const_mul, ← inverse_pair, pointwise_inversion hw]
    rfl
  · intro i hi
    exact (wave_integrable (integrable_spectrum hw) _).const_mul _

theorem resolvent_pair {a : ℝ} (ha : 0 < a) (z : ℝ) :
    (∫ t, wave z t * (2*a/(a^2+(2*π*t)^2) : ℝ)) = (green a z : ℂ) := by
  have he : 𝓕 (lift (green a)) = fun t => ((2*a/(a^2+(2*π*t)^2) : ℝ):ℂ) :=
    funext fun t => (angular_rescale _ t).trans (angular_green ha _)
  have fc : Continuous (lift (green a)) := by unfold lift green; fun_prop
  have hf : Integrable (𝓕 (lift (green a))) := by
    rw [he]
    have hp : (2*π:ℝ) ≠ 0 := by positivity
    have hx : Integrable (fun x : ℝ => (1+(x/a)^2)⁻¹) := by
      simpa [div_eq_mul_inv,mul_comm] using integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')
    have hn := (hx.comp_mul_left' hp).const_mul (2/a)
    apply Integrable.ofReal
    apply hn.congr
    filter_upwards with t
    change 2/a * (1+(2*π*t/a)^2)⁻¹ = 2*a/(a^2+(2*π*t)^2)
    field_simp
  have hi := congrFun (fc.fourierInv_fourier_eq (green_integrable ha).ofReal hf) z
  rw [inverse_pair, he] at hi
  exact hi
end PrimeTail

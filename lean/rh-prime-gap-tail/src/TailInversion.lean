import TailSpace
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open MeasureTheory Set Real
open scoped FourierTransform
noncomputable section
namespace PrimeTail

def lift (w : ℝ → ℝ) (x : ℝ) : ℂ := w x

theorem angular_rescale (w : ℝ → ℝ) (t : ℝ) :
    𝓕 (lift w) t = angular w (2 * π * t) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold angular lift
  congr 1
  funext u
  simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring_nf

theorem integrable_spectrum {w : ℝ → ℝ} (hw : Admissible w) :
    Integrable (𝓕 (lift w)) := by
  have hc : Continuous (𝓕 (lift w)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hw.2.1.ofReal
  apply (integrable_inv_one_add_sq.const_mul (J w)).mono' hc.aestronglyMeasurable
  filter_upwards with t
  rw [angular_rescale, ← div_eq_mul_inv]
  apply (angular_bound hw _).trans
  apply div_le_div_of_nonneg_left (cost_nonneg hw) (by positivity)
  have hp : 1 ≤ 2 * π := by linarith [Real.pi_gt_three]
  have hsq := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hp
  nlinarith [mul_nonneg (sub_nonneg.mpr hsq) (sq_nonneg t)]

theorem pointwise_inversion {w : ℝ → ℝ} (hw : Admissible w) :
    𝓕⁻ (𝓕 (lift w)) = lift w :=
  (Complex.continuous_ofReal.comp hw.1).fourierInv_fourier_eq hw.2.1.ofReal
    (integrable_spectrum hw)

theorem integrable_angular {w : ℝ → ℝ} (hw : Admissible w) :
    Integrable (angular w) := by
  have hp : (2 * π : ℝ) ≠ 0 := by positivity
  apply ((integrable_spectrum hw).comp_mul_left' (inv_ne_zero hp)).congr
  filter_upwards with t
  rw [angular_rescale]
  congr 1
  field_simp

end PrimeTail

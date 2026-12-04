import Spline
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Real MeasureTheory Set FourierTransform
noncomputable section
namespace SplineGap

def phase (w x : ℝ) : ℂ := Complex.exp ((w*x : ℝ) * Complex.I)
def moment (g : ℝ → ℝ) (w : ℝ) : ℂ := ∫ x, phase w x * g x

theorem momentFourier (g : ℝ → ℝ) (w : ℝ) :
    moment g w = 𝓕 (fun t => (g t : ℂ)) (-w/(2*π)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [phase, smul_eq_mul]
  congr 3
  field_simp
theorem momentBox (w : ℝ) : moment box w = (sinc (w/2) : ℝ) := by
  by_cases hw : w = 0
  · subst w
    simp [moment,phase,integral_complex_ofReal,boxIntegral]
  change (∫ x, phase w x * (box x : ℂ)) = _
  have he : (fun x => phase w x * (box x : ℂ)) =
      (Icc (-(1/2)) (1/2:ℝ)).indicator (phase w) := by
    ext x
    by_cases hx : x ∈ Icc (-(1/2)) (1/2:ℝ)
    · simp only [box,indicator_of_mem hx,Complex.ofReal_one,mul_one]
    · simp only [box,indicator_of_notMem hx,Complex.ofReal_zero,mul_zero]
  rw [he,integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num)]
  change (∫ x in -(1/2:ℝ)..1/2, (fun v : ℝ => Complex.exp (v*Complex.I)) (w*x)) = _
  rw [intervalIntegral.integral_comp_mul_left (fun v : ℝ => Complex.exp (v*Complex.I)) hw]
  rw [show w * -(1 / 2) = -(w/2) by ring, show w*(1/2) = w/2 by ring,
    integral_exp_mul_I_eq_sinc]
  simp [Complex.real_smul]
  field_simp [show (w:ℂ) ≠ 0 by exact_mod_cast hw]
theorem momentSpline (n : ℕ) (w : ℝ) :
    moment (spline n) w = (sinc (w/2) : ℂ)^(n+1) := by
  induction n with
  | zero => simpa [spline] using momentBox w
  | succ n ih =>
    have he : (fun x => (spline (n+1) x : ℂ)) =
        convolution (fun x => (spline n x : ℂ)) (fun x => (box x : ℂ))
          (ContinuousLinearMap.mul ℂ ℂ) volume := by
      ext x
      simp [spline,convolution_def,← integral_complex_ofReal]
    rw [momentFourier,he]
    exact (Real.fourier_mul_convolution_eq (E := ℝ) (R := ℂ)
      (splineIntegrable n).ofReal boxIntegrable.ofReal (-w/(2*π))).trans (by
        rw [pow_succ]
        exact congrArg₂ (· * ·) ((momentFourier (spline n) w).symm.trans ih)
          ((momentFourier box w).symm.trans (momentBox w)))
end SplineGap

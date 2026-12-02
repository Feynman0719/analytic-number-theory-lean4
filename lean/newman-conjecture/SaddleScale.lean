import GammaTail

noncomputable section
open Complex Real MeasureTheory
namespace Newman

/-- Exact average of the local exponential model, including its phase. -/
theorem slope_gaussian {ε : ℝ} (he : 0<ε) (U : ℂ) :
    (Real.sqrt (π*ε):ℂ)⁻¹ * (∫ v : ℝ, (density ε v:ℂ)*Complex.exp (I*v*U)) =
      Complex.exp (-(ε:ℂ)*U^2/4) := by
  have hr : (-(ε:ℂ)⁻¹).re < 0 := by
    rw [← Complex.ofReal_inv,← Complex.ofReal_neg,Complex.ofReal_re]
    exact neg_lt_zero.mpr (inv_pos.mpr he)
  have hn : (ε:ℂ)≠0 := by exact_mod_cast he.ne'
  have hc : (Real.sqrt (π*ε):ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr (mul_pos Real.pi_pos he)).ne'
  have eq (v : ℝ) : (density ε v:ℂ)*Complex.exp (I*v*U) =
      Complex.exp (-(ε:ℂ)⁻¹*(v:ℂ)^2 + (I*U)*v + 0) := by
    rw [density,Complex.ofReal_exp,← Complex.exp_add]
    push_cast
    congr 1
    ring
  simp_rw [eq]
  rw [integral_cexp_quadratic hr]
  have hroot : ((π:ℂ) / -(-(ε:ℂ)⁻¹))^(1/2:ℂ) = (Real.sqrt (π*ε):ℂ) := by
    rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
    push_cast
    simp
  rw [hroot,← mul_assoc,inv_mul_cancel₀ hc,one_mul]
  congr 1
  rw [mul_pow,I_sq]
  field_simp
  ring

private theorem real_slope_error {s : ℂ} (hs : 2≤s.re) :
    |(logDeriv prefactor s).re - Real.log (‖s‖/(2*π))/2| ≤ 7/‖s‖ := by
  have h := (Complex.abs_re_le_norm _).trans (prefactor_slope_bound hs)
  simpa only [Complex.sub_re,Complex.div_ofNat_re,Complex.log_re,norm_div,norm_mul,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_ofNat] using h

theorem saddle_scale_upper {s : ℂ} (hs : 2≤s.re) (hl : 24≤Real.log ‖s‖)
    {ε : ℝ} (he : 0<ε) :
    ‖Complex.exp (-(ε:ℂ)*(logDeriv prefactor s)^2/4)‖ ≤
      Real.exp (9*ε-ε*(Real.log ‖s‖)^2/64) := by
  have hr := hs.trans (Complex.re_le_norm s)
  have hr0 : 0<‖s‖ := by linarith
  have h := real_slope_error hs
  rw [Real.log_div hr0.ne' (by positivity)] at h
  have hc : Real.log (2*π) ≤ 5 := by
    rw [Real.log_le_iff_le_exp (by positivity)]
    linarith [Real.quadratic_le_exp_of_nonneg (by norm_num : (0:ℝ)≤5),Real.pi_lt_four]
  have hd : 7/‖s‖ ≤ 7/2 := by gcongr
  have hr' : Real.log ‖s‖/4 ≤ (logDeriv prefactor s).re := by linarith [(abs_le.mp h).1]
  have hsq := sq_le_sq' (by linarith : -(logDeriv prefactor s).re ≤ Real.log ‖s‖/4) hr'
  have him := sq_le_sq' (abs_le.mp (prefactor_im_slope hs)).1 (abs_le.mp (prefactor_im_slope hs)).2
  rw [Complex.norm_exp,Real.exp_le_exp]
  simp only [Complex.div_ofNat_re,neg_mul,Complex.neg_re,pow_two,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  nlinarith [mul_le_mul_of_nonneg_left hsq he.le, mul_le_mul_of_nonneg_left him he.le]

end Newman

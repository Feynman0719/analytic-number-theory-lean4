import NewmanDef

noncomputable section
open Complex MeasureTheory Real
namespace Newman

/-- Fourier transform of the unnormalized Gaussian, at twice the spatial variable. -/
theorem gaussian_wave {ε : ℝ} (he : 0 < ε) (u : ℝ) :
    (∫ v : ℝ, ((Real.exp (-v^2/ε) : ℝ) : ℂ) * Complex.exp (2*u*I*v)) =
    (Real.sqrt (π*ε) : ℂ) * Real.exp (-ε*u^2) := by
  have h : (-(ε : ℂ)⁻¹).re < 0 := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_neg, Complex.ofReal_re]
    exact neg_lt_zero.mpr (inv_pos.mpr he)
  have hε : (ε : ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hf := integral_cexp_quadratic h (2*u*I) 0
  convert hf using 1
  · apply integral_congr_ae
    filter_upwards with v
    rw [Complex.ofReal_exp, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  · rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity), Complex.ofReal_exp]
    push_cast
    simp only [neg_neg, div_inv_eq_mul, zero_sub, mul_pow, Complex.I_sq]
    congr 2
    field_simp
    ring

end Newman

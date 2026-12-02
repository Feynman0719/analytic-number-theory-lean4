import DirichletAverage
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma

noncomputable section
open Complex Real
namespace Newman

theorem prefactor_ne_zero {s : ℂ} (hs : 1 < s.re) : prefactor s ≠ 0 := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    (Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hs))) two_ne_zero

theorem logDeriv_prefactor {s : ℂ} (hs : 1 < s.re) :
    logDeriv prefactor s = 1/s + 1/(s-1) - Complex.log (π:ℂ)/2 + Complex.digamma (s/2)/2 := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s-1 ≠ 0 := sub_ne_zero.mpr (by rintro rfl; norm_num at hs)
  have hpi : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hn (n : ℕ) : s/2 ≠ -(n:ℂ) := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hd := ((hasDerivAt_id' s).div_const 2)
  have hg := (Complex.differentiableAt_Gamma _ hn).hasDerivAt.comp s hd
  have hc := (((hasDerivAt_id' s).neg).div_const 2).const_cpow (c := (π:ℂ)) (Or.inl hpi)
  have h := (((hasDerivAt_id' s).mul ((hasDerivAt_id' s).sub_const 1)).mul (hc.mul hg)).div_const 2
  have he : deriv prefactor s = _ := h.deriv
  rw [logDeriv_apply,he,Complex.digamma_def,logDeriv_apply,prefactor, Gammaℝ_def]
  dsimp
  have hpow : (π:ℂ)^(-s/2) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hpi)
  field_simp [h0,h1,hpow,Complex.Gamma_ne_zero hn]
  ring

end Newman

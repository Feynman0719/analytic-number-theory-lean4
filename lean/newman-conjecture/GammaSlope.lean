import DigammaBound
import GaussianShift

noncomputable section
open Complex Real Set
namespace Newman

private theorem log_scale {s : ℂ} (hs : 0 < s.re) :
    Complex.log (s/(2*(π:ℂ))) = Complex.log (s/2)-Complex.log (π:ℂ) := by
  have hx : s/2 ≠ 0 := div_ne_zero (fun h => by rw [h] at hs; simp at hs) two_ne_zero
  rw [show s/(2*(π:ℂ)) = (s/2) * (((π:ℝ)⁻¹:ℝ):ℂ) by push_cast; ring,
    Complex.log_mul_ofReal _ (inv_pos.mpr Real.pi_pos) _ hx,Real.log_inv,Complex.ofReal_neg,
    ← Complex.ofReal_log Real.pi_pos.le]
  ring

theorem prefactor_slope_bound {s : ℂ} (hs : 2≤s.re) :
    ‖logDeriv prefactor s - Complex.log (s/(2*(π:ℂ)))/2‖ ≤ 7/‖s‖ := by
  have hr := hs.trans (Complex.re_le_norm s)
  have hz : 0<s.re := by linarith
  have hhalf : 1≤‖s/2‖ := by rw [norm_div,Complex.norm_ofNat]; linarith
  have hd := digamma_log_bound (z := s/2) (by simpa using half_pos hz) hhalf
  rw [norm_div, Complex.norm_ofNat] at hd
  have hsub : ‖s‖-1 ≤ ‖s-1‖ := by
    have h := norm_add_le (s-1) 1
    simp at h
    linarith
  have hterm : ‖1/(s-1)‖ ≤ 2/‖s‖ := by
    simp only [norm_div,norm_one]
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith
  rw [logDeriv_prefactor (by linarith),log_scale hz]
  rw [show 1/s+1/(s-1)-Complex.log (π:ℂ)/2+Complex.digamma (s/2)/2-
    (Complex.log (s/2)-Complex.log (π:ℂ))/2 =
      (1/s + 1/(s-1))+(Complex.digamma (s/2)-Complex.log (s/2))/2 by ring]
  apply (norm_add_le _ _).trans
  have h := norm_add_le (1/s) (1/(s-1))
  rw [norm_div,norm_one] at h
  rw [norm_div,Complex.norm_ofNat]
  linarith only [hterm,h,hd,show 4/(‖s‖/2)=8/‖s‖ by ring,
    show 7/‖s‖=1/‖s‖+2/‖s‖+(8/‖s‖)/2 by ring]

theorem prefactor_im_slope {s : ℂ} (hs : 2≤s.re) : |(logDeriv prefactor s).im| ≤ 6 := by
  have ht := (Complex.abs_im_le_norm _).trans (prefactor_slope_bound hs)
  have hlog := Complex.abs_arg_le_pi (s/(2*(π:ℂ)))
  have hr := hs.trans (Complex.re_le_norm s)
  have hdiv : 7/‖s‖ ≤ 7/2 := by gcongr
  rw [Complex.sub_im,Complex.div_ofNat_im,Complex.log_im] at ht
  exact abs_le.mpr ⟨by linarith [(abs_le.mp ht).1,(abs_le.mp hlog).1,Real.pi_lt_four],
    by linarith [(abs_le.mp ht).2,(abs_le.mp hlog).2,Real.pi_lt_four]⟩

theorem prefactor_vertical_ratio {s : ℂ} (hs : 2 ≤ s.re) (v : ℝ) :
    ‖prefactor (s+I*v) / prefactor s‖ ≤ Real.exp (6*|v|) := by
  let f (x : ℝ) := Real.log ‖prefactor (s+I*x)‖
  have hreal (x : ℝ) : (s+I*x).re = s.re := by simp
  have hn (x : ℝ) : prefactor (s+I*x) ≠ 0 := by
    apply prefactor_ne_zero
    rw [hreal]
    linarith
  have hd (x : ℝ) : HasDerivAt f (-(logDeriv prefactor (s+I*x)).im) x := by
    let w := s+I*x
    have hp := (analytic_prefactor (w := w) (by change 0 < (s+I*x).re; rw [hreal]; linarith)).hasDerivAt
    let c := prefactor w
    have hc : c≠0 := hn x
    have harg := ((hasDerivAt_id' (x:ℂ)).const_mul I).const_add s
    have h := ((hp.comp (x:ℂ) harg).div_const c)
    have hsl : prefactor w / c ∈ Complex.slitPlane := by rw [show prefactor w=c by rfl,div_self hc]; simp
    have hlog := ((Complex.hasDerivAt_log hsl).comp (x:ℂ) h).real_of_complex.add_const (Real.log ‖c‖)
    apply (show HasDerivAt (fun y : ℝ => (Complex.log (prefactor (s+I*y)/c)).re + Real.log ‖c‖)
      (-(logDeriv prefactor w).im) x from ?_).congr_of_eventuallyEq
    · filter_upwards with y
      simp [f,Complex.log_re,Real.log_div (norm_ne_zero_iff.mpr (hn y)) (norm_ne_zero_iff.mpr hc)]
    · convert hlog using 1 <;> try rfl
      simp only [show prefactor w=c by rfl,div_self hc,inv_one,one_mul,mul_one]
      change -(deriv prefactor w / c).im = (deriv prefactor w * I / c).re
      rw [show deriv prefactor w * I / c = (deriv prefactor w / c)*I by ring,Complex.mul_I_re]
  have hLip := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hd x).hasDerivWithinAt) (C := 6)
    (fun x _ => by simpa [Real.norm_eq_abs] using prefactor_im_slope (s := s+I*x) (by simpa using hs))
    (mem_univ 0) (mem_univ v)
  have hp : prefactor s ≠ 0 := prefactor_ne_zero (by linarith)
  rw [norm_div,← Real.log_le_iff_le_exp (div_pos (norm_pos_iff.mpr (hn v)) (norm_pos_iff.mpr hp)),
    Real.log_div (norm_ne_zero_iff.mpr (hn v)) (norm_ne_zero_iff.mpr hp)]
  simpa [f,Real.norm_eq_abs] using (le_abs_self (f v-f 0)).trans hLip

end Newman

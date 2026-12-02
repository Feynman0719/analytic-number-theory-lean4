import GammaAvg
import KernelBounds

noncomputable section
open Complex MeasureTheory Real Set
namespace Newman

def density (ε v : ℝ) : ℝ := Real.exp (-v^2/ε)

private theorem density_int {ε : ℝ} (he : 0 < ε) : Integrable (density ε) := by
  unfold density
  simpa [div_eq_mul_inv, mul_comm, neg_mul, mul_neg] using integrable_exp_neg_mul_sq (inv_pos.mpr he)

private theorem int_wave {ε : ℝ} (he : 0 < ε) (u : ℝ) :
    Integrable (fun v : ℝ => (density ε v : ℂ) * Complex.exp (2*u*I*v)) := by
  apply (density_int he).mono' (by unfold density; fun_prop)
  filter_upwards with v
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (show 0 < density ε v from Real.exp_pos _), Complex.norm_exp]
  simp

private theorem gaussian_cos {ε : ℝ} (he : 0 < ε) (u : ℝ) (a : ℂ) :
    (∫ v : ℝ, (density ε v : ℂ) * Complex.cos (a + 2*u*v)) =
      (Real.sqrt (π*ε) : ℂ) * Real.exp (-ε*u^2) * Complex.cos a := by
  let w (x v : ℝ) := (density ε v : ℂ) * Complex.exp (2*x*I*v)
  have split (v : ℝ) : (density ε v : ℂ) * Complex.cos (a + 2*u*v) =
      (Complex.exp (a*I)*w u v + Complex.exp (-a*I)*w (-u) v)/2 := by
    simp only [Complex.cos,w,Complex.ofReal_neg]
    rw [show (a+2*(u:ℂ)*v)*I = a*I+2*u*I*v by ring,
        show -(a+2*(u:ℂ)*v)*I = -a*I+2*(-(u:ℂ))*I*v by ring, Complex.exp_add, Complex.exp_add]
    ring
  simp_rw [split]
  rw [integral_div, integral_add ((int_wave he u).const_mul _) ((int_wave he (-u)).const_mul _),
      integral_const_mul, integral_const_mul]
  simp only [density,gaussian_wave he, neg_sq, Complex.cos]
  ring

theorem norm_cos_bound (a : ℂ) : ‖Complex.cos a‖ ≤ Real.exp |a.im| := by
  rw [Complex.cos,norm_div]
  have ht := norm_add_le (Complex.exp (a*I)) (Complex.exp (-a*I))
  simp only [Complex.norm_exp, Complex.mul_I_re, Complex.neg_im, neg_neg] at ht
  have h1 := Real.exp_le_exp.mpr (neg_le_abs a.im)
  have h2 := Real.exp_le_exp.mpr (le_abs_self a.im)
  rw [Complex.norm_ofNat]
  linarith

theorem gaussian_average_H_zero {ε : ℝ} (he : 0 < ε) (z : ℂ) :
    (∫ v : ℝ, (density ε v : ℂ) * H 0 (z + 2*v)) =
    (Real.sqrt (π*ε) : ℂ) * H (-ε) z := by
  let F (v u : ℝ) := (density ε v : ℂ) * ((Phi u : ℂ) * Complex.cos ((z+2*v)*u))
  have integ : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioi 0))) := by
    apply ((density_int he).mul_prod (integrable_phi_exp |z.im|).norm).mono'
    · unfold F Function.uncurry density
      have hm : Measurable (fun p : ℝ × ℝ => Phi p.2) := measurable_phi.comp measurable_snd
      fun_prop
    · have hpos : ∀ᵐ p : ℝ × ℝ ∂volume.prod (volume.restrict (Ioi 0)), p.2 ∈ Ioi (0:ℝ) :=
        (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioi)).2
          (ae_of_all _ (fun _ : ℝ => ae_restrict_mem (μ := volume) measurableSet_Ioi))
      filter_upwards [hpos] with p hp
      rcases p with ⟨v,u⟩
      change 0 < u at hp
      change ‖(density ε v : ℂ) * ((Phi u : ℂ) * _)‖ ≤ density ε v * ‖Phi u * _‖
      simp only [norm_mul,Complex.norm_real, Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
        abs_of_pos (show 0 < density ε v from Real.exp_pos _)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      apply (norm_cos_bound ((z+2*v)*u)).trans
      apply Real.exp_le_exp.mpr
      simp [Complex.mul_im,abs_mul, abs_of_pos hp]
  calc
    _ = ∫ v : ℝ, ∫ u in Ioi (0:ℝ), F v u := by
      simp [F,H,integral_const_mul]
    _ = ∫ u in Ioi (0:ℝ), ∫ v : ℝ, F v u := integral_integral_swap integ
    _ = _ := by
      rw [H, ← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro u _
      have eq (v : ℝ) : F v u = (Phi u : ℂ) *
          ((density ε v : ℂ) * Complex.cos (z*u + 2*u*v)) := by
        simp only [F, show (z+2*(v:ℂ))*u = z*u+2*u*v by ring]
        ring
      simp_rw [eq,integral_const_mul,gaussian_cos he]
      push_cast
      ring

/-- Transport of the time-zero theta identity through the actual Gaussian integral. -/
theorem heat_xi_of_time_zero
    (hzero : ∀ s : ℂ, 8 * H 0 (-2*I*(s-1/2)) = xi s)
    {ε : ℝ} (he : 0 < ε) (s : ℂ) :
    8 * H (-ε) (-2*I*(s-1/2)) = X ε s := by
  let z := -2*I*(s-1/2)
  have arg (v : ℝ) : -2*I*(s+I*v-1/2) = z+2*v := by
    dsimp [z]
    ring_nf
    simp [I_sq]
  have idv (v : ℝ) : (Real.exp (-v^2/ε) : ℂ)*xi (s+I*v) =
      8*((density ε v : ℂ)*H 0 (z+2*v)) := by
    rw [← hzero, arg, density]
    ring
  unfold X
  simp_rw [idv]
  rw [integral_const_mul, gaussian_average_H_zero he z]
  have hn : (Real.sqrt (π*ε) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (mul_pos Real.pi_pos he)).ne'
  change 8 * H (-ε) z = _
  calc
    8 * H (-ε) z = (Real.sqrt (π*ε) : ℂ)⁻¹ * (Real.sqrt (π*ε) : ℂ) * (8*H (-ε) z) := by rw [inv_mul_cancel₀ hn, one_mul]
    _ = _ := by ring

end Newman

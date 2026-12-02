import ThetaReflection

noncomputable section
open Real Complex HurwitzZeta MeasureTheory Set Filter
namespace Newman

private def modified := (hurwitzEvenFEPair 0).f_modif

private theorem modified_at {u : ℝ} (hu : u ≠ 0) :
    modified (Real.exp (4*u)) = (2 * Real.exp (-u) * thetaTail |u| : ℝ) := by
  have h0 := Real.exp_pos (4*u)
  rcases lt_or_gt_of_ne hu with h | h
  · have hx : Real.exp (4*u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hr := thetaTail_reflect u
    rw [abs_of_neg h, sub_eq_iff_eq_add.mp hr, Real.sinh_eq, thetaTail]
    simp [modified,WeakFEPair.f_modif,hurwitzEvenFEPair,notMem_Ioi.mpr hx.le,
      mem_Ioo.mpr ⟨h0,hx⟩,evenKernel_eq_cosKernel_of_zero, ← Real.exp_mul,
      show 4*u* -(2:ℝ)⁻¹ = -(u+u) by ring, Real.exp_add,Real.exp_neg]
    field_simp
    ring
  · have hx : 1 < Real.exp (4*u) := Real.one_lt_exp_iff.mpr (by linarith)
    rw [abs_of_pos h,thetaTail]
    simp [modified,WeakFEPair.f_modif,hurwitzEvenFEPair,mem_Ioi.mpr hx,
      notMem_Ioo_of_ge hx.le,evenKernel_eq_cosKernel_of_zero, Real.exp_neg]
    field_simp

theorem completed_regular_theta_integral (s : ℂ) :
    completedRiemannZeta₀ s = 4 * ∫ u : ℝ,
      Complex.exp ((2*s-1)*u) * thetaTail |u| := by
  let f (x : ℝ) := (x:ℂ)^(s/2-1) * modified x
  change (∫ x in Ioi 0, f x) / 2 = _
  rw [← integral_comp_exp f]
  have scale := Measure.integral_comp_mul_left
    (fun x : ℝ => Real.exp x • f (Real.exp x)) 4
  simp only [abs_inv, abs_of_pos (by norm_num : (0:ℝ)<4), Complex.real_smul] at scale
  have eq : (∫ u : ℝ, ↑(Real.exp (4*u)) * f (Real.exp (4*u))) =
      2 * ∫ u : ℝ, Complex.exp ((2*s-1)*u) * thetaTail |u| := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [Measure.ae_ne volume (0:ℝ)] with u hu
    simp only [f,modified_at hu, Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos (4*u)).ne')]
    rw [← Complex.ofReal_log (Real.exp_nonneg _),Real.log_exp]
    simp only [Complex.ofReal_exp, Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat]
    rw [show Complex.exp (4*(u:ℂ)) * (Complex.exp (4*u*(s/2-1)) *
          (2*Complex.exp (-u)*thetaTail |u|)) =
        2*(Complex.exp (4*u)*Complex.exp (4*u*(s/2-1))*Complex.exp (-u)) * thetaTail |u| by ring]
    rw [← Complex.exp_add, ← Complex.exp_add]
    ring_nf
  simp only [Complex.real_smul] at *
  rw [eq] at scale
  simp only [Complex.ofReal_inv, Complex.ofReal_ofNat] at scale
  linear_combination -2 * scale

end Newman

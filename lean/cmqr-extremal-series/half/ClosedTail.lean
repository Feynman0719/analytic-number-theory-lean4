import Stair
open Real FourierTransform
noncomputable section
namespace CMQR
def variation : List ℚ → ℝ → ℝ
  | [], _ => 0
  | a::p,r => |(a:ℝ)| + r*variation p r

theorem normEvBound (p : List ℚ) (z : ℂ) : ‖ev p z‖ ≤ variation p ‖z‖ := by
  induction p with
  | nil => simp [ev,variation]
  | cons a p ih =>
    change ‖(a:ℂ)+z*ev p z‖ ≤ _
    apply (norm_add_le _ _).trans
    rw [norm_mul,variation,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs]
    exact add_le_add_right (mul_le_mul_of_nonneg_left ih (norm_nonneg _)) _

theorem stairTail (δ : ℝ) (vs : List ℚ) (x : ℝ) :
    2*π*‖𝓕 (fun t => (stair δ vs 1 0 t:ℂ)) x‖ ≤
      2*variation (jumps vs 1) (exp (π*δ)) / sqrt (1+4*x^2) := by
  have rn : ‖radial δ x‖=exp (π*δ) := by simp [radial,dir,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have dn : ‖dir x‖^2=1+4*x^2 := by
    rw [Complex.sq_norm]; simp [dir,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]; ring
  have root : sqrt (1+4*x^2)=‖dir x‖ := by rw [←dn,sqrt_sq (norm_nonneg _)]
  have dp := norm_pos_iff.mpr (dirNe x)
  have h := normEvBound (jumps vs 1) (radial δ x)
  rw [rn] at h
  rw [stairTransform,pow_zero,one_mul,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos,root]
  field_simp [pi_pos.ne',dp.ne']
  nlinarith [mul_le_mul_of_nonneg_right h (mul_pos pi_pos dp).le]
end CMQR

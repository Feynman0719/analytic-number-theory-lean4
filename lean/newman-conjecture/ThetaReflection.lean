import ThetaDifferential

noncomputable section
open Real HurwitzZeta
namespace Newman

def thetaTail (u : ℝ) : ℝ := Real.exp u / 2 * (cosKernel 0 (Real.exp (4*u))-1)

theorem thetaTail_hasSum (u : ℝ) :
    HasSum (fun n : ℕ => thetaMode (n+1) u) (thetaTail u) := by
  have h := (hasSum_nat_cosKernel₀ 0 (Real.exp_pos (4*u))).mul_left (Real.exp u/2)
  simp only [mul_zero, zero_mul, Real.cos_zero, mul_one] at h
  apply h.congr_fun
  intro n
  unfold thetaMode thetaArgument
  rw [sub_eq_add_neg, Real.exp_add]
  push_cast
  rw [show -(π * ((n:ℝ)+1)^2 * Real.exp (4*u)) = -π * ((n:ℝ)+1)^2 * Real.exp (4*u) by ring]
  ring

theorem thetaTail_reflect (u : ℝ) : thetaTail (-u) - thetaTail u = Real.sinh u := by
  have he := evenKernel_functional_equation 0 (Real.exp (4*u))
  rw [evenKernel_eq_cosKernel_of_zero, ← Real.exp_mul] at he
  simp only [one_div, ← Real.exp_neg] at he
  have ha : Real.exp (4*(-u)) = Real.exp (-(4*u)) := by congr 1; ring
  have hb : 4*u*(2:ℝ)⁻¹ = 2*u := by ring
  rw [hb] at he
  unfold thetaTail
  rw [he,ha,Real.sinh_eq]
  simp only [Real.exp_neg,show 2*u = u+u by ring, Real.exp_add]
  field_simp [Real.exp_ne_zero]
  ring

end Newman

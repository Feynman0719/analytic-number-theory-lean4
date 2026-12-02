import DHModel
noncomputable section
namespace RMap
open Real Complex
def b := 2 * Real.sin (Real.pi / 5)
lemma bpos : 0 < b := by
  unfold b
  have := Real.pi_pos
  exact mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
lemma doubleSin : 2 * Real.sin (2 * Real.pi / 5) = b * phi := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi/5) by ring, Real.sin_two_mul, Real.cos_pi_div_five]
  unfold b phi
  ring
lemma lengthEq : b * Real.sqrt (1+phi^2) = Real.sqrt 5 := by
  have h := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [Real.cos_pi_div_five] at h
  have h5 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have hphi : phi^2 = phi + 1 := by unfold phi; nlinarith
  have hb : b^2 = 3 - phi := by unfold b phi; nlinarith
  have hs := Real.sq_sqrt (show 0 ≤ 1+phi^2 by positivity)
  have hz : (b * Real.sqrt (1+phi^2))^2 = (Real.sqrt 5)^2 := by
    rw [mul_pow, hb, hs, hphi, h5]; nlinarith
  nlinarith [bpos, Real.sqrt_nonneg (1+phi^2), Real.sqrt_nonneg 5,
    mul_nonneg bpos.le (Real.sqrt_nonneg (1+phi^2))]
end RMap

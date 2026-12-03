import Series
namespace Cubefree.Improved
private theorem horizon {t : ℝ} (ht : 300 ≤ t) : 1000000000000*t ≤ Real.exp (t/7) := by
  have H := Real.pow_div_factorial_le_exp (t/7) (show 0 ≤ t/7 by linarith) 24
  have P := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 42)
    (show 42 ≤ t/7 by linarith) 23) (show 0 ≤ t/7 by linarith)
  apply le_trans _ H
  norm_num [Nat.factorial]
  rw [pow_succ]
  linarith only [ht,P]

theorem horizon_y {t : ℝ} (ht : 300 ≤ t) : 1000000000000*t ≤ (Real.exp (t/210))^30 := by
  rw [←Real.exp_nat_mul]; convert horizon ht using 2; ring

private theorem exp_floor {t : ℝ} {n b : ℕ} (tn : 21*(n:ℝ) ≤ t) (np : 1 ≤ n)
    (check : (b:ℝ)*21*n ≤ (2718/1000:ℝ)^n) : (b:ℝ)*t ≤ Real.exp (t/21) := by
  have E := Real.add_one_le_exp (t/21-n)
  have P := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2718/1000)
    (show (2718/1000:ℝ) ≤ Real.exp 1 by linarith only [Real.exp_one_gt_d9]) n
  have e : Real.exp 1^n=Real.exp (n:ℝ) := by rw [←Real.exp_nat_mul]; simp
  rw [e] at P
  have diff : 0 ≤ t/21-n := by linarith
  have en : 0 ≤ t/21-n+1 := by linarith
  have H := mul_le_mul (check.trans P) E en (Real.exp_pos _).le
  rw [←Real.exp_add,show (n:ℝ)+(t/21-n)=t/21 by ring] at H
  apply le_trans _ H
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast np
  nlinarith only [mul_nonneg (Nat.cast_nonneg b : (0:ℝ) ≤ b) (mul_nonneg (sub_nonneg.mpr n1) diff)]

theorem small_exp_margin {t : ℝ} (ht : 300 ≤ t) : 4000*t ≤ (Real.exp (t/210))^10 := by
  rw [←Real.exp_nat_mul,show ((10:ℕ):ℝ)*(t/210)=t/21 by ring]
  exact exp_floor (n:=14) (b:=4000) (by norm_num; linarith) (by decide) (by norm_num)

theorem strong_exp_margin {t : ℝ} (ht : 1100 ≤ t) : 100000000*t ≤ (Real.exp (t/210))^10 := by
  rw [←Real.exp_nat_mul,show ((10:ℕ):ℝ)*(t/210)=t/21 by ring]
  exact exp_floor (n:=30) (b:=100000000) (by norm_num; linarith) (by decide) (by norm_num)
end Cubefree.Improved

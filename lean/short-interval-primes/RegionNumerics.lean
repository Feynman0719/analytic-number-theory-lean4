/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Mathlib
namespace Salt.Tactic

/-- `Real.exp n = (Real.exp 1) ^ n` for a natural `n` — the rewrite every site does first. -/
theorem exp_nat_eq_pow (n : ℕ) : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by
  rw [← Real.exp_nat_mul, mul_one]

/-- `c ≤ exp n` from `c ≤ 2.7182818283 ^ n` (the d9 lower bound of `e`, `Real.exp_one_gt_d9`). -/
theorem le_exp_nat_of_le_pow (n : ℕ) {c : ℝ} (h : c ≤ (2.7182818283 : ℝ) ^ n) :
    c ≤ Real.exp (n : ℝ) := by
  rw [exp_nat_eq_pow]
  exact le_trans h (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n)

/-- `c < exp n` from `c < 2.7182818283 ^ n` (the d9 lower bound of `e`). -/
theorem lt_exp_nat_of_lt_pow (n : ℕ) {c : ℝ} (h : c < (2.7182818283 : ℝ) ^ n) :
    c < Real.exp (n : ℝ) :=
  lt_of_lt_of_le h (le_exp_nat_of_le_pow n le_rfl)

/-- `exp n ≤ c` from `2.7182818286 ^ n ≤ c` (the d9 upper bound of `e`, `Real.exp_one_lt_d9`). -/
theorem exp_nat_le_of_pow_le (n : ℕ) {c : ℝ} (h : (2.7182818286 : ℝ) ^ n ≤ c) :
    Real.exp (n : ℝ) ≤ c := by
  rw [exp_nat_eq_pow]
  exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le n) h

/-- `exp n < c` from `2.7182818286 ^ n < c`. -/
theorem exp_nat_lt_of_pow_lt (n : ℕ) {c : ℝ} (h : (2.7182818286 : ℝ) ^ n < c) :
    Real.exp (n : ℝ) < c :=
  lt_of_le_of_lt (exp_nat_le_of_pow_le n le_rfl) h

/-- `log d ≤ k` from `d ≤ 2.7182818283 ^ k` and `0 < d`, at an integer `k`. -/
theorem log_le_nat_of_le_pow (k : ℕ) {d : ℝ} (hd : 0 < d) (h : d ≤ (2.7182818283 : ℝ) ^ k) :
    Real.log d ≤ (k : ℝ) :=
  (Real.log_le_iff_le_exp hd).mpr (le_exp_nat_of_le_pow k h)

/-- `k ≤ log d` from `2.7182818286 ^ k ≤ d` and `0 < d`, at an integer `k`. -/
theorem nat_le_log_of_pow_le (k : ℕ) {d : ℝ} (hd : 0 < d) (h : (2.7182818286 : ℝ) ^ k ≤ d) :
    (k : ℝ) ≤ Real.log d :=
  (Real.le_log_iff_exp_le hd).mpr (exp_nat_le_of_pow_le k h)

end Salt.Tactic
namespace Salt.SW
lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hsx
  have h2 : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx.le
  linarith
end Salt.SW

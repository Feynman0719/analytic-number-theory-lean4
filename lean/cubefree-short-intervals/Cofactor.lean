import Cubefree
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Cubefree

theorem unique_cube_root {x h : ℝ} {k p q : ℕ} (hx : 0 ≤ x)
    (hk : 1 ≤ k) (hp : p < q) (hlo : x < (k : ℝ)*p^3)
    (hhi : (k : ℝ)*q^3 ≤ x+h) : 3*x^(2/3 : ℝ) < h := by
  have hkr : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hpr : (p:ℝ)+1 ≤ q := by exact_mod_cast hp
  have hr := Real.rpow_le_rpow hx hlo.le (by norm_num : 0 ≤ (2/3 : ℝ))
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity : 0 ≤ (p:ℝ))] at hr
  norm_num at hr
  have hkpow : (k:ℝ)^(2/3:ℝ) ≤ k := by
    simpa using Real.rpow_le_rpow_of_exponent_le hkr (by norm_num : (2/3:ℝ) ≤ 1)
  have hc := mul_le_mul_of_nonneg_right hkpow (sq_nonneg (p:ℝ))
  have hq := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (p:ℝ)+1) hpr 3
  have hd := mul_le_mul_of_nonneg_left hq (by positivity : (0:ℝ) ≤ k)
  nlinarith only [hr,hc,hlo,hhi,hd,hkr,show 0 ≤ (k:ℝ)*p by positivity]
end Cubefree
namespace Cubefree
theorem small_through_exp_eight {C x : ℝ} (hx : 2 ≤ x) (hu : x ≤ Real.exp 8)
    (hc : optimal ≤ C) : Good C x := by
  apply small_interval hx (hu.trans_lt ?_) hc
  calc
    Real.exp 8 = (Real.exp 1)^8 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.7182818286:ℝ)^8 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
    _ < 3001 := by norm_num

theorem middle_length {x : ℝ} (hx : 1 ≤ x) : (13/10)*scale x < 3*x^(2/3:ℝ) := by
  have hpos : 0<x := by linarith
  have ht := Real.log_nonneg hx
  have ht' := Real.add_one_le_exp ((11/21:ℝ)*Real.log x)
  have h : (13/10:ℝ)*Real.log x < 3*Real.exp ((11/21:ℝ)*Real.log x) := by linarith
  have hh := mul_lt_mul_of_pos_left h (Real.rpow_pos_of_pos hpos (1/7:ℝ))
  have he : Real.exp ((11/21:ℝ)*Real.log x) = x^(11/21:ℝ) := by
    rw [Real.rpow_def_of_pos hpos, mul_comm]
  rw [he] at hh
  have he' : x^(2/3:ℝ) = x^(1/7:ℝ)*x^(11/21:ℝ) := by
    rw [← Real.rpow_add hpos]; norm_num
  unfold scale
  rw [he']
  linarith only [hh]
end Cubefree

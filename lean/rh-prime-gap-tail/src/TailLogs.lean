import TailArithmetic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
namespace PrimeTail
open Real
noncomputable section

theorem log40 {x : ℝ} (hx : 10^18 < x) : 40 ≤ log x := by
  have h := log_le_log (by positivity : (0:ℝ) < 2^58) (show (2:ℝ)^58 ≤ x by linarith)
  rw [log_pow] at h
  norm_num at h
  linarith [log_two_gt_d9]

theorem log_three_le : log 3 ≤ 1.2 := by
  have h := log_le_log (by positivity : (0:ℝ)<3^3) (by norm_num : (3:ℝ)^3 ≤ 2^5)
  rw [log_pow,log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

theorem log42_le : log 42 ≤ 3.75 := by
  have h := log_le_log (by positivity : (0:ℝ)<42^5) (by norm_num : (42:ℝ)^5 ≤ 2^27)
  rw [log_pow,log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

theorem log3x_le {x : ℝ} (hx : 10^18<x) : log (3*x) ≤ 1.03*log x := by
  rw [log_mul (by norm_num) (by linarith)]
  linarith [log40 hx,log_three_le]

theorem formula_error_le {x : ℝ} (hx : 10^18 < x) :
    10*log (3*x)*log (log (3*x)) ≤ (log x)^2 := by
  have hL := log40 hx
  have hl := log3x_le hx
  have hz : 1 < 3*x := by linarith
  have harg := log_le_log (log_pos hz) (show log (3*x) ≤ 42*(log x/40) by linarith)
  rw [log_mul (by norm_num) (by linarith : log x/40 ≠ 0)] at harg
  have ht := log_le_sub_one_of_pos (by linarith : 0<log x/40)
  have hlog : log (log (3*x)) ≤ 0.094 * log x := by linarith [log42_le]
  have H := mul_le_mul_of_nonneg_left hlog (log_pos hz).le
  have H' := mul_le_mul_of_nonneg_right hl (show 0 ≤ 0.094*log x by linarith)
  nlinarith [sq_nonneg (log x)]

theorem log_sq_small {x : ℝ} (hx : 10^18 < x) : (log x)^2 ≤ 0.003*sqrt x := by
  let t := x^(1/(8:ℝ))
  have hx0 : 0<x := by linarith
  have ht : 0<t := Real.rpow_pos_of_pos hx0 _
  have h8 : t^8=x := by
    dsimp [t]
    rw [← Real.rpow_natCast,← Real.rpow_mul hx0.le]
    norm_num
  have h100 : 150 ≤ t := by
    by_contra! H
    have := pow_lt_pow_left₀ H ht.le (by decide : 8≠0)
    nlinarith only [this,h8,hx]
  have hs : sqrt x=t^4 := by
    rw [← h8, show t^8=(t^4)^2 by ring, Real.sqrt_sq (by positivity)]
  have hlog := log_le_sub_one_of_pos ht
  have he : log t = (1/8)*log x := Real.log_rpow hx0 _
  have hsq := mul_self_le_mul_self (by linarith [log40 hx] : 0≤log x) (show log x≤8*t by linarith)
  have hh := mul_self_le_mul_self (by norm_num : (0:ℝ)≤150) h100
  rw [hs]
  nlinarith [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr hh)]

theorem pp_numeric {x y δ : ℝ} (hx : 10^18 < x) (hy : x ≤ y) (hδ : 0≤δ)
    (hδx : (6/1.001)*(log x)^2 ≤ δ*x) :
    (1+δ*sqrt y)*log (3*x)*(5/2+(log (3*x)/log 2)/48) ≤ 0.018*δ*y := by
  have hL := log40 hx
  have hz : 1≤3*x := by linarith
  have h2 : 2/3 ≤ log 2 := by linarith [log_two_gt_d9]
  have h3 := log3x_le hx
  have hh : log (3*x)/log 2 ≤ 1.55*log x := by
    apply (div_le_iff₀ (by linarith)).mpr
    nlinarith [mul_nonneg (by linarith : 0≤log x) (sub_nonneg.mpr h2)]
  have H := mul_le_mul_of_nonneg_left (by linarith : 5/2+log (3*x)/log 2/48 ≤ 0.095*log x)
    (log_nonneg hz)
  have H' := mul_le_mul_of_nonneg_right h3 (show 0≤0.095*log x by linarith)
  have hZ : log (3*x)*(5/2+log (3*x)/log 2/48) ≤ 0.098*(log x)^2 := by nlinarith [sq_nonneg (log x)]
  have hS := (log_sq_small hx).trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hy) (by norm_num))
  have hy0 : 0 ≤ y := by linarith
  have main := mul_le_mul_of_nonneg_left hZ (show 0≤1+δ*sqrt y by positivity)
  have small := mul_le_mul_of_nonneg_right hS (mul_nonneg hδ (sqrt_nonneg y))
  have he := Real.sq_sqrt hy0
  have hdy := mul_le_mul_of_nonneg_left hy hδ
  nlinarith [show δ*sqrt y*sqrt y=δ*y by rw [mul_assoc,← sq,he]]
end
end PrimeTail

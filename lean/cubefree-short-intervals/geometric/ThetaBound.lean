import FactorialWeights
open Real Finset
namespace Cubefree

private theorem fac_hi (n : ℕ) (hn : 0<n) :
    log n.factorial ≤ n*log n-n+log n+1 := by
  have h := Real.sum_log_le (x:=n) (by exact_mod_cast hn)
  simpa [Real.sum_log_eq_log_factorial] using h

private theorem fac_lo (n : ℕ) : (n:ℝ)*log n-n ≤ log n.factorial := by
  simpa [Real.sum_log_eq_log_factorial] using Real.le_sum_log_nat n

private theorem slope : 30*log 30-15*log 15-10*log 10-6*log 6+5*log 4 ≤ 35 := by
  have H := Real.log_le_log (by norm_num : 0<(30:ℝ)^30*4^5)
    (by norm_num : (30:ℝ)^30*4^5 ≤ (2:ℝ)^50*15^15*10^10*6^6)
  repeat' rw [Real.log_mul (by norm_num) (by norm_num)] at H
  simp only [Real.log_pow] at H
  push_cast at H
  linarith only [H,Real.log_two_lt_d9]

theorem theta_thirty (k : ℕ) (hk : 0<k) :
    Chebyshev.theta (30*(k:ℝ)) ≤ 35*k+2*log (30*k)+2 := by
  have H := theta_step (30*k)
  have d (m : ℕ) (hm : m∣30) : 30*k/m=(30/m)*k := by rw [Nat.mul_comm 30 k,Nat.mul_div_assoc k hm,Nat.mul_comm]
  rw [d 6 (by decide),d 30 (by decide),d 2 (by decide),d 3 (by decide),d 5 (by decide)] at H
  norm_num at H
  have θ := Chebyshev.theta_le_log4_mul_x (x:=5*(k:ℝ)) (by positivity)
  have K : 0<(k:ℝ) := by exact_mod_cast hk
  have hi₁ := fac_hi (30*k) (by omega)
  have hi₂ := fac_hi k hk
  have l₁ := fac_lo (15*k)
  have l₂ := fac_lo (10*k)
  have l₃ := fac_lo (6*k)
  push_cast at hi₁ l₁ l₂ l₃
  rw [Real.log_mul (by norm_num) K.ne'] at hi₁ l₁ l₂ l₃
  have L := mul_le_mul_of_nonneg_right slope K.le
  rw [Real.log_mul (by norm_num) K.ne']
  linarith only [H,θ,hi₁,hi₂,l₁,l₂,l₃,L,Real.log_nonneg (by norm_num : (1:ℝ)≤30)]

theorem theta_explicit {x : ℝ} (hx : 0≤x) :
    Chebyshev.theta x ≤ 7/6*x+37+2*log (x+30) := by
  let k := ⌊x/30⌋₊+1
  have hlo := Nat.lt_floor_add_one (x/30)
  have hhi := Nat.floor_le (show 0≤x/30 by positivity)
  have H : x≤30*(k:ℝ) := by dsimp [k]; push_cast; linarith only [hlo]
  have H' : 30*(k:ℝ)≤x+30 := by dsimp [k]; push_cast; linarith only [hhi]
  have T := (Chebyshev.theta_mono H).trans (theta_thirty k (by dsimp [k]; omega))
  have P : 0<30*(k:ℝ) := by dsimp [k]; positivity
  linarith only [T,H',Real.log_le_log P H']
private theorem baseSlope : 30*log 30-15*log 15-10*log 10-6*log 6 ≤ 111/4 := by
  have H := Real.log_le_log (by norm_num : 0<(30:ℝ)^30)
    (by norm_num : (30:ℝ)^30 ≤ (2:ℝ)^40*15^15*10^10*6^6)
  repeat' rw [Real.log_mul (by norm_num) (by norm_num)] at H
  simp only [Real.log_pow] at H
  push_cast at H
  linarith only [H,Real.log_two_lt_d9]

theorem theta_thirty_step (k : ℕ) (hk : 0<k) :
    Chebyshev.theta (30*(k:ℝ)) ≤ Chebyshev.theta (5*k)+(111/4)*k+2*log (30*k)+2 := by
  have H := theta_step (30*k)
  have d (m : ℕ) (hm : m∣30) : 30*k/m=(30/m)*k := by rw [Nat.mul_comm 30 k,Nat.mul_div_assoc k hm,Nat.mul_comm]
  rw [d 6 (by decide),d 30 (by decide),d 2 (by decide),d 3 (by decide),d 5 (by decide)] at H
  norm_num at H
  have K : 0<(k:ℝ) := by exact_mod_cast hk
  have hi₁ := fac_hi (30*k) (by omega)
  have hi₂ := fac_hi k hk
  have l₁ := fac_lo (15*k)
  have l₂ := fac_lo (10*k)
  have l₃ := fac_lo (6*k)
  push_cast at hi₁ l₁ l₂ l₃
  rw [Real.log_mul (by norm_num) K.ne'] at hi₁ l₁ l₂ l₃
  have L := mul_le_mul_of_nonneg_right baseSlope K.le
  rw [Real.log_mul (by norm_num) K.ne']
  linarith only [H,hi₁,hi₂,l₁,l₂,l₃,L,Real.log_nonneg (by norm_num : (1:ℝ)≤30)]


theorem theta_refined {x : ℝ} (hx : 0≤x) :
    Chebyshev.theta x ≤ 403/360*x+74+4*log (x+35) := by
  let k := ⌊x/30⌋₊+1
  have hlo := Nat.lt_floor_add_one (x/30)
  have hhi := Nat.floor_le (show 0≤x/30 by positivity)
  have H : x≤30*(k:ℝ) := by dsimp [k]; push_cast; linarith only [hlo]
  have H' : 30*(k:ℝ)≤x+30 := by dsimp [k]; push_cast; linarith only [hhi]
  have T := (Chebyshev.theta_mono H).trans (theta_thirty_step k (by dsimp [k]; omega))
  have T' := theta_explicit (x:=5*k) (by positivity)
  have K : 0<(k:ℝ) := by dsimp [k]; positivity
  have L := Real.log_le_log (show 0<30*(k:ℝ) by positivity) (show 30*(k:ℝ)≤x+35 by linarith)
  have L' := Real.log_le_log (show 0<5*(k:ℝ)+30 by positivity) (show 5*(k:ℝ)+30≤x+35 by linarith)
  linarith only [T,T',H',L,L']
end Cubefree

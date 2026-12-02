import WeylBlocks
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
open Salt.ExpSum Finset Real
namespace ShortPrimes

theorem critical_dyadic_block (t : ℝ) (ht : 2 ≤ t) (N : ℕ) (hN : 3 ≤ N) (top : (N:ℝ) ≤ t^2) :
    ‖∑ n ∈ Ioc N (2*N), (n:ℂ)^(-((1/2:ℂ)+(t:ℂ)*Complex.I))‖ ≤
      (2*144*256)*t^(1/6:ℝ) := by
  let m := (N:ℝ)
  have mp : 0 < m := by dsimp [m];exact_mod_cast (show 0<N by omega)
  have m1 : 1 ≤ m := by dsimp [m];exact_mod_cast (show 1≤N by omega)
  have tp : 0 < t := by linarith
  have one := Real.one_le_rpow (by linarith : 1≤t) (by norm_num : (0:ℝ)≤1/6)
  by_cases large : t ≤ m
  · let B := 2*π*(2*m+1)/t
    have bp : 0≤B := by dsimp [B];positivity
    have W := zeta_weighted_block (1/2) t (by norm_num) N (2*N) (by omega) (by omega) B bp
      (fun y h1 h2 => zeta_block_kusmin_prefix t tp N large (by omega) y h1 (by exact_mod_cast h2))
    have ms := Real.rpow_le_rpow mp.le top (by norm_num : (0:ℝ)≤1/2)
    rw [← Real.rpow_natCast_mul tp.le] at ms
    norm_num at ms
    have factor : m^(-(1/2):ℝ)*m = m^(1/2:ℝ) := by rw [← Real.rpow_add_one mp.ne'];norm_num
    have b : B ≤ 24*m/t := by
      dsimp [B];apply div_le_div_of_nonneg_right _ tp.le
      nlinarith only [mul_le_mul_of_nonneg_right (le_of_lt pi_lt_four) (show 0≤2*m+1 by linarith),m1]
    push_cast at W
    apply W.trans
    calc
      m^(-(1/2):ℝ)*B ≤ m^(-(1/2):ℝ)*(24*m/t) := mul_le_mul_of_nonneg_left b (Real.rpow_nonneg mp.le _)
      _ = 24*(m^(-(1/2):ℝ)*m)/t := by ring
      _ ≤ 24 := by rw [factor,div_le_iff₀ tp];linarith only [ms]
      _ ≤ _ := by linarith only [one]
  by_cases small : m ≤ t^(2/3:ℝ)
  · have W := derivative_weighted_block t tp N 3 hN (Or.inr rfl)
    norm_num1 at W
    have ms := Real.rpow_le_rpow mp.le small (by norm_num : (0:ℝ)≤1/2)
    rw [← Real.rpow_mul tp.le] at ms
    change m^(1/2:ℝ) ≤ _ at ms
    have term := mul_le_mul_of_nonneg_left ms (Real.rpow_nonneg tp.le (-(1/6):ℝ))
    rw [← Real.rpow_add tp,show (-(1/6):ℝ)+2/3*(1/2)=1/6 by norm_num] at term
    simp only [Real.rpow_zero,mul_one] at W
    dsimp only [m] at term
    linarith only [W,term]
  · have W := derivative_weighted_block t tp N 2 hN (Or.inl rfl)
    norm_num1 at W
    have mlo := Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos tp (2/3)) (le_of_not_ge small) (by norm_num : (-(1/2):ℝ)≤0)
    rw [← Real.rpow_mul tp.le] at mlo
    have a := mul_le_mul_of_nonneg_left mlo (Real.rpow_nonneg tp.le (1/2:ℝ))
    rw [← Real.rpow_add tp,show (1/2:ℝ)+2/3*(-(1/2))=1/6 by norm_num] at a
    have mhi := Real.rpow_le_rpow mp.le (le_of_not_ge large) (by norm_num : (0:ℝ)≤1/2)
    have b := mul_le_mul_of_nonneg_left mhi (Real.rpow_nonneg tp.le (-(1/2):ℝ))
    rw [← Real.rpow_add tp,neg_add_cancel,Real.rpow_zero] at b
    dsimp only [m] at a b
    linarith only [W,a,b,one]
end ShortPrimes

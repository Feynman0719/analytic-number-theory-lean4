import GrowthDensity
noncomputable section
set_option autoImplicit false
open Real Ingham InghamFinish
namespace ShortPrimes

/-- Density form of Ingham's growth-to-density argument, including the
critical edge and all heights down to two. The sole analytic input is explicit. -/
theorem density_from_critical_growth {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1) (gr : CriticalGrowth c) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ, 1/2 ≤ σ → σ ≤ 1 → 2 ≤ T →
      (zeroCount σ T:ℝ) ≤ C*T^((2+4*c)*(1-σ))*(log T)^3 := by
  obtain ⟨F,fp,inside⟩ := growth_density_interior hc hc' gr
  obtain ⟨G,gp,count⟩ := total_count
  let B := G*8*log 8/(log 2)^3
  let D := G*exp 4
  have Bp : 0 < B := by dsimp [B];positivity
  have Dp : 0 < D := by dsimp [D];positivity
  refine ⟨max F (max B D),lt_of_lt_of_le fp (le_max_left ..),?_⟩
  intro σ T hlo hhi ht
  let k := (2+4*c)*(1-σ)
  have kp : 0 ≤ k := mul_nonneg (by linarith) (by linarith)
  have tp : 0 < T := by linarith
  have lp := log_pos (by linarith : 1 < T)
  have p1 := Real.one_le_rpow (by linarith : 1 ≤ T) kp
  by_cases large : 8 ≤ T
  · by_cases hσ : 1/2+2/log T ≤ σ
    · exact (inside σ T large hσ hhi).trans (by gcongr;exact le_max_left ..)
    · have k0 : 2*(1-σ) ≤ k := by dsimp [k];nlinarith [mul_nonneg hc (sub_nonneg.mpr hhi)]
      have hσ' : σ-1/2 < 2/log T := by linarith only [lt_of_not_ge hσ]
      have h := (lt_div_iff₀ lp).mp hσ'
      have gain : T^(1-k) ≤ exp 4 := by
        rw [Real.rpow_def_of_pos tp];apply exp_le_exp.mpr
        nlinarith only [h,mul_le_mul_of_nonneg_right k0 lp.le]
      have TB : T ≤ exp 4*T^k := calc
        _ = T^(1-k)*T^k := by rw [← rpow_add tp,sub_add_cancel,rpow_one]
        _ ≤ _ := mul_le_mul_of_nonneg_right gain (Real.rpow_nonneg tp.le _)
      have ll : log T ≤ log T^3 := by nlinarith [log_large large,mul_nonneg (show 0 ≤ (log T)^2-1 by nlinarith [log_large large]) lp.le]
      calc
        _ ≤ G*T*log T := count σ T hlo ht
        _ ≤ G*(exp 4*T^k)*log T^3 := by gcongr
        _ = D*T^k*log T^3 := by dsimp [D];ring
        _ ≤ _ := by gcongr;exact (le_max_right B D).trans (le_max_right ..)
  · have l2 : 0 < log 2 := log_pos (by norm_num)
    have L := Real.log_le_log (by norm_num : (0:ℝ)<2) ht
    have upper := (count σ T hlo ht).trans (show G*T*log T ≤ G*8*log 8 by
      gcongr <;> linarith)
    have eq : B*(log 2)^3=G*8*log 8 := div_mul_cancel₀ _ (pow_ne_zero _ l2.ne')
    calc
      _ ≤ B*(log 2)^3 := eq ▸ upper
      _ ≤ B*T^k*(log T)^3 := mul_le_mul (le_mul_of_one_le_right Bp.le p1)
        (pow_le_pow_left₀ l2.le L 3) (by positivity) (by positivity)
      _ ≤ _ := by gcongr;exact (le_max_left B D).trans (le_max_right ..)
end ShortPrimes

import Bands
namespace Cubefree

theorem band_length {k : ℕ} {x C : ℝ} (hk : (2:ℝ)^k ≤ x)
    (hr : 2*(rootLower k)^7 ≤ 2^k) (hc : optimal ≤ C) :
    (lengthAt k:ℝ) ≤ C*scale x := by
  have hx : 0 < x := (show 0 < (2:ℝ)^k by positivity).trans_le hk
  have he : (2:ℝ)*(rootLower k:ℝ)^7 ≤ x := by
    exact (show (2:ℝ)*(rootLower k:ℝ)^7 ≤ (2:ℝ)^k by exact_mod_cast hr).trans hk
  have hh := Real.rpow_le_rpow (by positivity : 0≤(2:ℝ)*(rootLower k:ℝ)^7) he (by norm_num : 0≤(1/7:ℝ))
  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast_mul (by positivity : 0≤(rootLower k:ℝ))] at hh
  norm_num at hh
  have hl := Real.log_le_log (by positivity) hk
  rw [Real.log_pow] at hl
  have hprod := mul_le_mul hh hl (mul_nonneg (Nat.cast_nonneg k) (Real.log_pos (by norm_num)).le)
    (Real.rpow_nonneg hx.le _)
  have hs : 0 < scale 2 := scale_pos (by norm_num)
  have hscale : 0 ≤ scale x := by
    apply mul_nonneg (Real.rpow_nonneg hx.le _)
    apply Real.log_nonneg
    exact (one_le_pow₀ (by norm_num : (1:ℝ)≤2)).trans hk
  calc
    _ ≤ optimal*scale x := by
      unfold optimal
      rw [one_div,inv_mul_eq_div]
      apply (le_div_iff₀ hs).2
      unfold lengthAt scale
      push_cast
      linarith only [hprod]
    _ ≤ _ := mul_le_mul_of_nonneg_right hc hscale

theorem good_through_medium {x C : ℝ} (hx : 2≤x) (hu : x≤5*(2:ℝ)^59/4)
    (hc : optimal ≤ C) : Good C x := by
  by_cases hs : x < 3001
  · exact small_interval hx hs hc
  let N := ⌊x⌋₊
  let k := Nat.log 2 N
  have hNx : (N:ℝ)≤x := Nat.floor_le (by linarith)
  have hn : 3001≤N := Nat.le_floor (by linarith : (3001:ℝ)≤x)
  have h1 : 2^k ≤ N := Nat.pow_log_le_self _ (by omega)
  have h2 : N < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) N
  have hlo : 11≤k := Nat.le_log_of_pow_le (by decide) (by omega)
  have hNcap : N ≤ 5*2^59/4 := by
    norm_num at hu ⊢
    exact_mod_cast hNx.trans hu
  have h59 : k<60 := by
    by_contra! hh
    have h := Nat.pow_le_pow_right (by decide : 0<2) hh
    omega
  have he := List.all_eq_true.mp bands_checked k (List.mem_range.mpr h59)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at he
  have hok := he.resolve_left (by omega)
  obtain ⟨hr,hl,hpow,hcost⟩ := hok
  have hcap : N≤capAt k := by unfold capAt; split <;> omega
  have hcost' := Nat.div_le_div_right (Nat.add_le_add_right hcap (lengthAt k)) (c:=(cutAt k+1)^3)
  obtain ⟨n,hm,hfree⟩ := wheel_cost N (lengthAt k) (cutAt k) hl (hpow.trans (Nat.pow_le_pow_left h1 _))
    (lt_of_le_of_lt (Nat.add_le_add_left hcost' _) hcost)
  obtain ⟨hn₁,hn₂⟩ := Finset.mem_Ioc.mp hm
  refine ⟨n,hfree,?_,?_⟩
  · exact (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hn₁)
  · have hlen := band_length ((show (2:ℝ)^k ≤ N by exact_mod_cast h1).trans hNx) hr hc
    have hnr : (n:ℝ) ≤ N+(lengthAt k:ℝ) := by exact_mod_cast hn₂
    linarith

theorem good_through_exp41 {x C : ℝ} (hx : 2≤x) (hu : x ≤ Real.exp 41)
    (hc : optimal ≤ C) : Good C x := by
  apply good_through_medium hx (hu.trans ?_) hc
  calc
    Real.exp 41 = Real.exp 1 ^ 41 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ (2.7182818286:ℝ)^41 := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _
    _ ≤ _ := by norm_num
end Cubefree

namespace Cubefree
theorem medium_iff (C : ℝ) :
    (∀ x : ℝ, 2≤x → x≤5*(2:ℝ)^59/4 → Good C x) ↔ optimal≤C := by
  exact ⟨fun h => necessary (h 2 (by norm_num) (by norm_num)),
    fun hc _ hx hu => good_through_medium hx hu hc⟩
end Cubefree

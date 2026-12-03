import ThetaBound
import Bands
open Real Finset MeasureTheory intervalIntegral

namespace Cubefree

private theorem theta_linear {t : ℝ} (ht : 16384≤t) : Chebyshev.theta t ≤ 113/100*t := by
  have T := theta_refined (by linarith : 0≤t)
  have L := Real.log_le_sub_one_of_pos (show 0<(t+35)/16384 by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at L
  have hlog : log 16384 = 14*log 2 := by rw [show (16384:ℝ)=2^14 by norm_num,Real.log_pow]; norm_num
  rw [hlog] at L
  linarith only [T,L,ht,Real.log_two_lt_d9]

private theorem log_ge_nine {t : ℝ} (ht : 16384≤t) : 9≤ log t := by
  have L := Real.log_le_log (by norm_num : (0:ℝ)<16384) ht
  rw [show (16384:ℝ)=2^14 by norm_num,Real.log_pow] at L
  push_cast at L
  linarith only [Real.log_two_gt_d9,L]

private theorem at_cut : (Nat.primeCounting 16384:ℝ) ≤ 2509 := by
  have sub : Nat.primesLE 16384 ⊆ wheel.toFinset ∪ survivors wheel 16384 := by
    intro p hp
    obtain ⟨h,hp'⟩ := Nat.mem_primesLE.mp hp
    by_cases hw : p∈wheel
    · exact mem_union_left _ (List.mem_toFinset.mpr hw)
    · apply mem_union_right
      apply survivor_spec.mpr
      refine ⟨hp'.pos,h,?_⟩
      intro d hd hdv
      rcases (Nat.dvd_prime hp').mp hdv with e|e
      · exact (wheel_prime hd).ne_one e
      · exact hw (e ▸ hd)
  have H := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.primesLE_card_eq_primeCounting,phi_correct wheel _ (fun _ h => wheel_prime h)
    (List.Nodup.filter _ List.nodup_range)] at H
  have n : wheel.toFinset.card+phiCount wheel 16384≤2509 := by decide
  exact_mod_cast H.trans n

private noncomputable def derivTerm (t : ℝ) := (log t-2)/(log t)^3

private theorem derivative_at {t : ℝ} (ht : 16384≤t) :
    HasDerivAt (fun u : ℝ => u/(log u)^2) (derivTerm t) t := by
  have tp : 0<t := by linarith
  have lp := Real.log_pos (by linarith : 1<t)
  have H := (hasDerivAt_id t).div ((Real.hasDerivAt_log tp.ne').pow 2) (pow_ne_zero _ lp.ne')
  convert H using 1
  · rfl
  unfold derivTerm
  simp only [id_eq,Pi.pow_apply]
  field_simp
  ring

theorem prime_upper {x : ℝ} (hx : 16384≤x) :
    (Nat.primeCounting ⌊x⌋₊:ℝ) ≤ 2509+113/100*x/log x+
      (113/100)*(13/10)*x/(log x)^2 := by
  let f (t : ℝ) := Chebyshev.theta t/(t*(log t)^2)
  let K : ℝ := (113/100)*(13/10)
  have fi {a b : ℝ} (h : 2≤a) (h' : a≤b) : IntervalIntegrable f volume a b := by
    rw [intervalIntegrable_iff,Set.uIoc_of_le h']
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set
      (fun t ht => ⟨h.trans ht.1.le,ht.2⟩)
  have di : IntervalIntegrable derivTerm volume 16384 x := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have p : t≠0 := by linarith [ht.1]
    have l : log t≠0 := (Real.log_pos (by linarith [ht.1])).ne'
    unfold derivTerm
    apply ContinuousAt.continuousWithinAt
    exact ((Real.continuousAt_log p).sub continuousAt_const).div ((Real.continuousAt_log p).pow 3) (pow_ne_zero _ l)
  have dom (t : ℝ) (ht : t∈Set.Icc 16384 x) : f t ≤ K*derivTerm t := by
    have tp : 0<t := by linarith [ht.1]
    have L := log_ge_nine ht.1
    have lp : 0<log t := by linarith
    dsimp [f,K,derivTerm]
    apply le_trans (div_le_div_of_nonneg_right (theta_linear ht.1) (by positivity))
    field_simp
    linarith only [L]
  have main := intervalIntegral.integral_mono_on hx (fi (by norm_num) hx) (di.const_mul K) dom
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => derivative_at (Set.uIcc_of_le hx ▸ ht).1) di] at main
  have A := Chebyshev.primeCounting_eq_theta_div_log_add_integral (show 2≤x by linarith)
  have B := Chebyshev.primeCounting_eq_theta_div_log_add_integral (show (2:ℝ)≤16384 by norm_num)
  change _ = _ + ∫ t in (2:ℝ)..x, f t at A
  change _ = _ + ∫ t in (2:ℝ)..16384, f t at B
  rw [←intervalIntegral.integral_add_adjacent_intervals (b:=(16384:ℝ))
    (fi (by norm_num) (by norm_num)) (fi (by norm_num) hx)] at A
  norm_num only [Nat.floor_ofNat] at B
  have E := div_le_div_of_nonneg_right (theta_linear hx) (Real.log_nonneg (show 1≤x by linarith))
  have h0 := div_nonneg (Chebyshev.theta_nonneg 16384) (Real.log_nonneg (by norm_num : (1:ℝ)≤16384))
  have low : (∫ t in (2:ℝ)..16384, f t) ≤ 2509 := by linarith only [B,at_cut,h0]
  have tail := main.trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (show 0≤(16384:ℝ)/(log 16384)^2 by positivity)) (show 0≤K by dsimp [K]; norm_num))
  rw [A]
  calc
    _ ≤ 113/100*x/log x+(2509+K*(x/(log x)^2)) := add_le_add E (add_le_add low tail)
    _ = _ := by dsimp [K]; ring
end Cubefree

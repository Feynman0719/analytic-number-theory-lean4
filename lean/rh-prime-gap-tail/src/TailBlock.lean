import TailLayerCake
import TailSharp
open MeasureTheory Set Real intervalIntegral
noncomputable section
namespace PrimeTail

theorem log_log_cut {L : ℝ} (hL : 10^14≤L) : log L ≤ 0.000001*L := by
  have h0 : 0<L := by linarith
  have ht : 10^7 ≤ sqrt L := by
    apply (Real.le_sqrt (by positivity) h0.le).mpr
    norm_num at hL ⊢
    exact hL
  have h := log_le_sub_one_of_pos (sqrt_pos.mpr h0)
  rw [Real.log_sqrt h0.le] at h
  nlinarith [mul_nonneg (sqrt_nonneg L) (sub_nonneg.mpr ht),sq_sqrt h0.le]

theorem block_bound (I : RHPrimeGapInput) (rh : RiemannHypothesis) {x : ℝ}
    (hx : 10^18<x) (hL : 10^14≤log x) : blockMoment x ≤ 4.539*x*(log x)^3 := by
  let L := log x
  let A := L^2
  let B := L^4
  let D := exp (0.50001*L)
  have hx0 : 0<x := by linarith
  have hl : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0<L := by linarith
  have hA : 0<A := pow_pos hL0 _
  have hB : 0<B := pow_pos hL0 _
  have hD : 0<D := exp_pos _
  have hAB : A≤B := pow_le_pow_right₀ hl (by decide)
  have small := log_log_cut hL
  change log L ≤ 0.000001*L at small
  have hBD : B ≤ D := by
    apply (log_le_log_iff hB hD).mp
    change log (L^4) ≤ log (exp (0.50001*L))
    rw [log_pow, log_exp]
    norm_num
    linarith
  have hmax : (4/3)*sqrt x*log x ≤ D := by
    apply (log_le_log_iff (mul_pos (mul_pos (by norm_num) (sqrt_pos.mpr hx0)) hL0) hD).mp
    rw [log_mul (by positivity) hL0.ne', log_mul (by norm_num) (sqrt_pos.mpr hx0).ne',
      log_sqrt hx0.le]
    change log (4/3)+L/2+log L ≤ log (exp (0.50001*L))
    rw [log_exp]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4/3)]
  have hcalc := layer_cake hD.le (fun n hn =>
    (I.maximal rh x hx n (mem_indices.mp hn).1 (mem_indices.mp hn).2.1).1.le.trans hmax)
  have hs : (∫ t in 0..A, tail x t) ≤ 1.001*x*A := by
    have hc (t : ℝ) : tail x t ≤ 1.001*x := by
      have h := tail_le_span (N := t) hx0.le (show 0≤0.001*x by positivity) (fun n hn =>
        (I.maximal rh x hx n (mem_indices.mp hn).1 (mem_indices.mp hn).2.1).2.le)
      linarith
    have h := integral_mono_on hA.le (tail_integrable x _ _) (g := fun _ => 1.001*x)
      intervalIntegrable_const (fun t _ => hc t)
    simpa [mul_comm,mul_left_comm,mul_assoc] using h
  have hmid : (∫ t in A..B, tail x t) ≤ 24*x*L^2*(2*log L) := by
    have hi : IntervalIntegrable (fun t : ℝ => (24*x*L^2)*t⁻¹) volume A B := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      have ht0 := hA.trans_le ((uIcc_of_le hAB) ▸ ht).1
      fun_prop (disch := positivity)
    have hm := integral_mono_on hAB (tail_integrable x _ _) hi (fun t ht =>
      (uniform_tail I rh (by linarith : 2≤x) (hA.trans_le ht.1)).le)
    rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hA hB,log_div hB.ne' hA.ne'] at hm
    dsimp only [A,B] at hm
    rw [log_pow,log_pow] at hm
    norm_num at hm
    linarith only [hm]
  have hlarge : (∫ t in B..D, tail x t) ≤
      15.553*x*(((log (8*x/B))^3-(log (8*x/D))^3)/3) := by
    let f := fun t : ℝ => (15.553*x)*((log (8*x/t))^2/t)
    have hi : IntervalIntegrable f volume B D := by
      apply ContinuousOn.intervalIntegrable
      intro t ht
      have ht0 := hB.trans_le ((uIcc_of_le hBD) ▸ ht).1
      dsimp [f]; fun_prop (disch := positivity)
    have hh := integral_mono_on hBD (tail_integrable x _ _) hi (fun t ht => by
      apply (sharp_tail I rh hx (by linarith) ht.1).trans_eq
      dsimp [f]; ring)
    dsimp [f] at hh
    rw [intervalIntegral.integral_const_mul,log_kernel_primitive _ _ _ hB hBD (by positivity)] at hh
    exact hh
  have hLB : log (8*x/B) ≤ L := by
    apply log_le_log (by positivity)
    apply (div_le_iff₀ hB).mpr
    have h8 : 8 ≤ B := by
      apply le_trans _ (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) (show 2≤L by dsimp [L]; linarith) 4)
      norm_num
    linarith [mul_le_mul_of_nonneg_left h8 hx0.le]
  have hLD : 0.49999*L ≤ log (8*x/D) := by
    rw [log_div (by positivity) hD.ne',log_mul (by norm_num) hx0.ne']
    dsimp only [D]
    rw [log_exp]
    change _ ≤ log 8 + L - _
    linarith [log_nonneg (by norm_num : (1:ℝ)≤8)]
  have cubB := (Odd.pow_le_pow (by decide : Odd 3)).mpr hLB
  have cubD := (Odd.pow_le_pow (by decide : Odd 3)).mpr hLD
  have hm := mul_le_mul_of_nonneg_left (show 2*log L ≤ 0.000002*L by linarith) (show 0≤24*x*L^2 by positivity)
  have hlg := mul_le_mul_of_nonneg_left (show ((log (8*x/B))^3-(log (8*x/D))^3)/3 ≤
    (L^3-(0.49999*L)^3)/3 by linarith) (show 0≤15.553*x by positivity)
  rw [hcalc,← integral_add_adjacent_intervals (tail_integrable x 0 A) (tail_integrable x A D),
    ← integral_add_adjacent_intervals (tail_integrable x A B) (tail_integrable x B D)]
  change _ ≤ 4.539*x*L^3
  have hc : 1000 ≤ L := by dsimp [L]; linarith
  have ht := mul_nonneg (show 0≤x*L^2 by positivity) (sub_nonneg.mpr hc)
  dsimp only [A] at hs
  nlinarith only [hs,hmid,hlarge,hm,hlg,ht,mul_nonneg hx0.le (pow_nonneg hL0.le 3)]

end PrimeTail

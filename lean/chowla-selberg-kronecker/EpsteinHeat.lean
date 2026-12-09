import KroneckerLimit
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation

open KroneckerLimit Complex Filter Real Set Asymptotics
open scoped Topology UpperHalfPlane
namespace ChowlaSelberg.Heat
noncomputable section
abbrev Grid := ℤ × ℤ
def Q (τ : ℍ) (v : Grid) : ℝ := ‖(v.1:ℂ)*τ+v.2‖^2/τ.im
theorem qnn (τ : ℍ) (v : Grid) : 0 ≤ Q τ v := by unfold Q; positivity
theorem qzero (τ : ℍ) (v : Grid) : Q τ v = 0 ↔ v = 0 := by
  rw [Q,div_eq_zero_iff,or_iff_left τ.im_pos.ne',sq_eq_zero_iff,norm_eq_zero]
  constructor
  · intro h
    have hi := congrArg Complex.im h
    simp at hi
    have hm : v.1 = 0 := by rcases hi with h|h; exact h; exact False.elim (τ.im_pos.ne' h)
    simp [hm] at h
    exact Prod.ext hm h
  · rintro rfl; simp

theorem qterm (τ : ℍ) (v : Grid) (s : ℝ) : (Q τ v)^(-s) = KroneckerLimit.term τ s v := by
  rw [Q,Real.div_rpow (sq_nonneg _) τ.im_pos.le,← Real.rpow_natCast_mul (norm_nonneg _)]
  rw [Real.rpow_neg τ.im_pos.le,div_inv_eq_mul]; push_cast
  unfold KroneckerLimit.term; rw [mul_neg,mul_comm]

def kern (τ : ℍ) (v : Grid) (t : ℝ) : ℂ := (Real.exp (-π*Q τ v*t):ℝ)
def tail (τ : ℍ) (v : Grid) (t : ℝ) : ℂ := if v = 0 then 0 else kern τ v t
def theta (τ : ℍ) (t : ℝ) := ∑' v, kern τ v t
private theorem bound {τ : ℍ} (v : Grid) {t : ℝ} (ht : 0 < t) (k : ℕ) :
    ‖tail τ v t‖ ≤ (k.factorial : ℝ) / π^k * (t^k)⁻¹ * (Q τ v)^(-(k:ℝ)) := by
  by_cases h : v = 0
  · simp only [tail,ite_eq_left h,norm_zero]; positivity [qnn τ v]
  have hq := (qnn τ v).lt_of_ne (Ne.symm (mt (qzero τ v).mp h))
  have hp : 0 < π*Q τ v*t := by positivity
  rw [tail,ite_eq_right h,kern,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
    Real.rpow_neg hq.le,Real.rpow_natCast,show -π*Q τ v*t = -(π*Q τ v*t) by ring,Real.exp_neg]
  have he := Real.pow_div_factorial_le_exp _ hp.le k
  field_simp [Real.pi_pos.ne',hq.ne',ht.ne',Real.exp_ne_zero] at he ⊢
  rw [mul_pow,mul_pow] at he; nlinarith only [he]
theorem tail_summable (τ : ℍ) {t : ℝ} (ht : 0 < t) : Summable (tail τ · t) := by
  apply Summable.of_norm_bounded _ (fun v ↦ bound v ht 2)
  apply Summable.mul_left
  simpa only [qterm,Nat.cast_ofNat] using summable_epstein τ (by norm_num : (1:ℝ)<2)

theorem full_summable (τ : ℍ) {t : ℝ} (ht : 0 < t) : Summable (kern τ · t) := by
  have he (v : Grid) : kern τ v t = tail τ v t + (if v = 0 then 1 else 0) := by
    by_cases h : v = 0 <;> simp [h,tail,kern,Q]
  simp_rw [he]
  exact (tail_summable τ ht).add (hasSum_ite_eq _ _).summable

theorem tail_sum (τ : ℍ) {t : ℝ} (ht : 0 < t) : ∑' v, tail τ v t = theta τ t - 1 := by
  have h := (full_summable τ ht).tsum_eq_add_tsum_ite (0:Grid)
  simpa [theta,tail,kern,Q] using (eq_sub_of_add_eq' h.symm)

theorem theta_int (τ : ℍ) : MeasureTheory.LocallyIntegrableOn (theta τ) (Ioi 0) := by
  apply ContinuousOn.locallyIntegrableOn _ measurableSet_Ioi
  intro t ht
  have ht' : 0 < t := ht
  have hcont : ContinuousOn (fun t ↦ ∑' v, tail τ v t) (Ioi (t/2)) := by
    apply continuousOn_tsum (f := tail τ) (u := fun v ↦ (2:ℝ)/π^2 * ((t/2)^2)⁻¹ * (Q τ v)^(-(2:ℝ)))
    · intro v; change ContinuousOn (fun t ↦ if v = 0 then 0 else ((Real.exp (-π*Q τ v*t):ℝ):ℂ)) _
      by_cases h : v = 0 <;> simp [h] <;> fun_prop
    · apply Summable.mul_left
      simpa only [qterm] using summable_epstein τ (by norm_num : (1:ℝ)<2)
    · intro v x hx
      have hx' : t/2 < x := hx
      have H := bound (τ := τ) v (show 0 < x by linarith) 2
      norm_num only [Nat.factorial, Nat.reduceMul,Nat.cast_ofNat,Nat.cast_one,mul_one] at H
      apply H.trans
      gcongr
      · positivity [qnn τ v]
  have hl : (fun x ↦ (∑' v, tail τ v x) + 1) =ᶠ[𝓝 t] theta τ := by
    filter_upwards [lt_mem_nhds ht'] with x hx
    rw [tail_sum τ hx,sub_add_cancel]
  exact (((hcont.continuousAt (isOpen_Ioi.mem_nhds (show t/2<t by linarith))).add_const 1).congr
    hl).continuousWithinAt

theorem theta_decay (τ : ℍ) (r : ℝ) : (fun t ↦ theta τ t - 1) =O[atTop] (fun t : ℝ ↦ t^r) := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 (-r))
  have hk' : 1 < (k:ℝ) := lt_of_le_of_lt (le_max_left ..) hk
  let C := (k.factorial:ℝ)/π^k
  let A := ∑' v, (Q τ v)^(-(k:ℝ))
  have hs : Summable (fun v ↦ (Q τ v)^(-(k:ℝ))) := by simpa only [qterm] using summable_epstein τ hk'
  apply Asymptotics.IsBigO.of_bound (C*A)
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht
  have ht' : 0 < t := zero_lt_one.trans_le ht
  rw [← tail_sum τ ht',Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg ht'.le _)]
  calc
    _ ≤ ∑' v, ‖tail τ v t‖ := norm_tsum_le_tsum_norm (tail_summable τ ht').norm
    _ ≤ ∑' v, C*(t^k)⁻¹*(Q τ v)^(-(k:ℝ)) := (tail_summable τ ht').norm.tsum_le_tsum
      (fun v ↦ bound v ht' k) (hs.mul_left _)
    _ = C*A * t^(-(k:ℝ)) := by rw [tsum_mul_left,Real.rpow_neg ht'.le,Real.rpow_natCast]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht (by linarith [le_max_right (1:ℝ) (-r)]))
      apply mul_nonneg (by dsimp [C]; positivity)
      exact tsum_nonneg (fun v ↦ Real.rpow_nonneg (qnn τ v) _)
end
end ChowlaSelberg.Heat

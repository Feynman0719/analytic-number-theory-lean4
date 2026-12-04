import NormCheck
open Real MeasureTheory Set Function Finset
noncomputable section
namespace SplineGap

private theorem evenSupportIntegral (g : ℝ → ℝ) (hg : Continuous g)
    (he : ∀ x, |g (-x)|=|g x|) (hs : support g ⊆ Set.Icc (-radius) radius) :
    ∫ x, |g x| = 2 * ∫ x in (0:ℝ)..radius, |g x| := by
  have hc : ∀ x ∉ Set.Icc (-radius) radius, |g x|=0 :=
    fun x hx => abs_eq_zero.mpr (notMem_support.mp (fun hh => hx (hs hh)))
  have hcut : ∫ x, |g x| = ∫ x in Set.Icc (-radius) radius, |g x| :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hc).symm
  rw [hcut,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num [radius]),
    ←intervalIntegral.integral_add_adjacent_intervals (b := (0:ℝ)) (hg.abs.intervalIntegrable _ _)
      (hg.abs.intervalIntegrable _ _)]
  have hn := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := radius) (fun x => |g x|)
  simp only [neg_zero,he] at hn
  linarith
private theorem sumIntervals (g : ℝ → ℝ) (hg : Continuous g) (a n : ℕ) :
    ∫ x in (a:ℝ)..(a:ℝ)+n, g x =
      ∑ j ∈ range n, ∫ u in (0:ℝ)..1, g ((a+j:ℕ)+u) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have en := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 1) g ((a:ℝ)+n)
    rw [zero_add,add_comm 1] at en
    have e : (∫ x in ((a:ℝ)+n)..(a:ℝ)+n+1, g x) = ∫ u in (0:ℝ)..1, g ((a+n:ℕ)+u) := by
      rw [←en]
      simp only [Nat.cast_add,add_comm _ (_+_)]
    rw [Finset.sum_range_succ,←ih,←e,intervalIntegral.integral_add_adjacent_intervals
      (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    push_cast
    rw [add_assoc]
private theorem scaledIntegral (g : ℝ→ℝ) (hg : Continuous g) (he : ∀ x, |g (-x)|=|g x|)
    (hs : support g ⊆ Set.Icc (-radius) radius) (v : ℝ→ℝ) (c : ℝ) (hc : 0<c)
    (hv : ∀ t, g (t/28)=c*v t) :
    ∫ x, |g x| = (c/14) * ∑ j ∈ range 163, unitAbs v j := by
  have hs0 := sumIntervals (fun t => |g (t/28)|) (hg.comp (continuous_id.div_const _)).abs 0 163
  simp only [Nat.cast_zero,Nat.cast_ofNat,zero_add] at hs0
  rw [intervalIntegral.integral_comp_div (fun t => |g t|) (by norm_num : (28:ℝ) ≠ 0)] at hs0
  simp only [zero_div,smul_eq_mul] at hs0
  simp_rw [hv,abs_mul,abs_of_pos hc,intervalIntegral.integral_const_mul] at hs0
  rw [←Finset.mul_sum] at hs0
  rw [evenSupportIntegral g hg he hs]
  unfold unitAbs radius
  linarith only [hs0]
theorem norm0Sum : (∫ t, |W t|) = (1/14) * ∑ j ∈ range 163, unitAbs v0 j :=
  scaledIntegral W W_continuous (fun x => by rw [W_even]) W_support _ 1 zero_lt_one (by simp [v0])
theorem norm1Sum : (∫ t, |deriv W t|) = 2 * ∑ j ∈ range 163, unitAbs v1 j := by
  have h := scaledIntegral (deriv W) W1continuous (fun x => by rw [W1odd,abs_neg]) W1support
    v1 28 (by norm_num) (by intro t; simp [v1]; ring)
  norm_num at h
  exact h
theorem norm2Sum : (∫ t, |deriv (deriv W) t|) = 56 * ∑ j ∈ range 163, unitAbs v2 j := by
  have h := scaledIntegral (deriv (deriv W)) W2continuous (fun x => by rw [W2even]) W2support
    v2 784 (by norm_num) (by intro t; simp [v2]; ring)
  norm_num at h
  exact h
theorem riseSum : (∫ t in (1:ℝ)..radius, max (deriv W t) 0) =
    ∑ j ∈ range 135, unitPositive v1 (28+j) := by
  let f := fun t : ℝ => max (deriv W t) 0
  have h := sumIntervals (fun t => f (t/28)) (((W1continuous.max continuous_const).comp
    (continuous_id.div_const _))) 28 135
  norm_num only [Nat.cast_ofNat,show (28:ℝ)+135=163 by norm_num] at h
  rw [intervalIntegral.integral_comp_div f (by norm_num : (28:ℝ)≠0)] at h
  have he (u : ℝ) : f (u/28) = 28*max (v1 u) 0 := by
    rw [show 28*max (v1 u) 0 = max (28*(v1 u)) 0 by rw [mul_max_of_nonneg _ _ (by norm_num : (0:ℝ)≤28),mul_zero]]
    unfold f v1
    congr 1
    ring
  simp_rw [he,intervalIntegral.integral_const_mul] at h
  rw [←Finset.mul_sum] at h
  norm_num only [div_self (by norm_num : (28:ℝ) ≠ 0),smul_eq_mul] at h
  change (∫ x in (1:ℝ)..163/28, f x) = _
  unfold unitPositive
  linarith only [h]
end SplineGap

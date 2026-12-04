import MR5Parseval

noncomputable section
set_option autoImplicit false
open Finset Set MeasureTheory Complex
namespace MR2016

def logWindow (S : Finset ℕ) (a : ℕ → ℂ) (r x : ℝ) :=
  ((Real.exp (-x)/(Real.exp r-1):ℝ):ℂ) *
    ∑ n ∈ S, if x≤Real.log n ∧ Real.log n<x+r then a n else 0

def transfer (r t : ℝ) : ℂ :=
  ((Real.exp r:ℂ)*oscillation t (-r)-1)/((Real.exp r-1:ℝ):ℂ)

private lemma window_id (u x r : ℝ) (rp : 0≤r) :
    (Real.exp r:ℂ)*causalKernel (u-r) x-causalKernel u x =
      if x≤u ∧ u<x+r then (Real.exp (u-x):ℂ) else 0 := by
  by_cases h : u<x
  · have hi : u-r<x := by linarith
    simp [causalKernel,h,hi,not_le.mpr h,←Complex.exp_add]; ring_nf
  · by_cases hi : u-r<x
    · have sl : u<x+r := by linarith
      simp [causalKernel,h,hi,le_of_not_gt h,sl,←Complex.exp_add]; ring_nf
    · have sl : ¬u<x+r := by linarith
      simp [causalKernel,h,hi,sl]

/-- Exact logarithmic Parseval identity for the difference of two relative
averages. The multiplier is explicit and the coefficient sequence is finite. -/
theorem short_long_log_parseval (S : Finset ℕ) (a : ℕ → ℂ) (r R : ℝ)
    (rp : 0<r) (Rp : 0<R) (pos : ∀ n ∈ S, 0<n) :
    2*(∫ x : ℝ, ‖logWindow S a r x-logWindow S a R x‖^2) =
      ∫ t : ℝ, ‖dirBlock S a t*(transfer r t-transfer R t)‖^2*cauchyWeight t := by
  classical
  let b := fun n : ℕ => a n/(n:ℂ)
  let v := fun i : ℕ => if i=0 then 0 else if i=1 then -r else -R
  let A : ℂ := ((Real.exp r-1:ℝ):ℂ)⁻¹
  let B : ℂ := ((Real.exp R-1:ℝ):ℂ)⁻¹
  let c := fun i : ℕ => if i=0 then B-A else if i=1 then A*(Real.exp r:ℂ) else -B*(Real.exp R:ℂ)
  let K := Finset.range 3
  have expand (g : ℝ → ℂ) : (∑ j ∈ K,c j*g (v j)) =
      A*((Real.exp r:ℂ)*g (-r)-g 0)-B*((Real.exp R:ℂ)*g (-R)-g 0) := by
    simp [K,c,v,Finset.sum_range_succ]; ring
  have time (x : ℝ) : (∑ n ∈ S,b n*∑ j ∈ K,c j*causalKernel (Real.log n+v j) x) =
      logWindow S a r x-logWindow S a R x := by
    unfold logWindow; rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro n hn
    have np : 0<(n:ℝ) := Nat.cast_pos.mpr (pos n hn)
    have nz : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (pos n hn).ne'
    rw [expand (fun s => causalKernel (Real.log n+s) x)]
    simp only [add_zero,←sub_eq_add_neg,window_id _ _ _ rp.le,window_id _ _ _ Rp.le]
    rw [Real.exp_sub,Real.exp_log np,Real.exp_neg]
    dsimp only [b,A,B]; push_cast
    split_ifs <;> field_simp <;> ring
  have freq (t : ℝ) : (∑ n ∈ S, b n*oscillation t (Real.log n))=dirBlock S a t := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have nz : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (pos n hn).ne'
    dsimp [b,oscillation]
    rw [Complex.cpow_add _ _ nz,Complex.cpow_one,Complex.cpow_def_of_ne_zero nz,←Complex.natCast_log]
    push_cast; rw [div_mul_eq_div_div, div_eq_mul_inv (a n / (n:ℂ)), ←Complex.exp_neg]; congr 2; ring
  have kern (t : ℝ) : (∑ j ∈ K,c j*oscillation t (v j))=transfer r t-transfer R t := by
    rw [expand]; simp [transfer,oscillation,A,B,div_eq_mul_inv]; ring
  simpa only [time,freq,kern] using translated_prefix_parseval S K b c (fun n => Real.log n) v
end MR2016

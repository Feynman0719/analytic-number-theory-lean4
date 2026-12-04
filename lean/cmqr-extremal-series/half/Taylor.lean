import Score
open Real MeasureTheory Set Filter
noncomputable section
namespace CMQR
def trunc (n : ℕ) (x : ℝ) := ∑ j ∈ Finset.range (n+1), x^j / j.factorial
theorem truncLower (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : trunc n x ≤ exp x :=
  sum_le_exp_of_nonneg hx _
private theorem truncDeriv (n : ℕ) (x : ℝ) : HasDerivAt (trunc (n+1)) (trunc n x) x := by
  induction n with
  | zero =>
    have hh : trunc 1 = fun y => 1+y := by funext y; norm_num [trunc,Finset.sum_range_succ]
    rw [hh]; simpa [trunc] using (hasDerivAt_id x).const_add 1
  | succ n ih =>
    have step (z : ℝ) : trunc (n+1+1) z = trunc (n+1) z + z^(n+1+1)/(n+1+1).factorial := by
      unfold trunc; rw [Finset.sum_range_succ]
    rw [funext step]
    convert ih.add (((hasDerivAt_id x).pow (n+1+1)).div_const ((n+1+1).factorial:ℝ)) using 1
    · rfl
    rw [show trunc (n+1) x = trunc n x + x^(n+1)/(n+1).factorial by unfold trunc; rw [Finset.sum_range_succ]]
    simp only [Nat.factorial_succ (n+1),Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_one_sub_one,id_eq,mul_one]
    field_simp
theorem truncUpper {y : ℝ} (hy : 0≤y) : exp (-y) ≤ trunc 28 (-y) := by
  let f := fun x : ℝ => exp x * trunc 28 (-x)
  have der (x : ℝ) : HasDerivAt f (exp x * ((-x)^28/(Nat.factorial 28))) x := by
    have d := (Real.hasDerivAt_exp x).mul ((truncDeriv 27 (-x)).comp x (hasDerivAt_neg x))
    convert d using 1
    · rfl
    change _ = exp x * trunc 28 (-x) + _
    rw [show trunc 28 (-x) = trunc 27 (-x) + (-x)^28/(Nat.factorial 28) by unfold trunc; rw [Finset.sum_range_succ]]
    ring
  have mono : Monotone f := monotone_of_deriv_nonneg (fun x => (der x).differentiableAt)
    (fun x => by rw [(der x).deriv]; positivity)
  have h := mono hy
  change exp 0 * trunc 28 0 ≤ exp y * trunc 28 (-y) at h
  have hz : trunc 28 0 = 1 := by norm_num [trunc,Finset.sum_range_succ]
  rw [Real.exp_zero,hz,one_mul] at h
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (exp_pos y)]
  linarith
end CMQR

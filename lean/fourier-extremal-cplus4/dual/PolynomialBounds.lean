import PackedDigits
open Polynomial Finset
namespace SplineGap.Dual
theorem coefficientBound (n m k : ℕ) (a b : ℕ → ℤ) {A B : ℤ}
    (hA : 0≤A) (hB : 0≤B) (ha : ∀ i<n,|a i|≤A) (hb : ∀ i<m,|b i|≤B) :
    |((slicePoly a n)*(slicePoly b m)).coeff k| ≤ (min n (k+1):ℕ)*A*B := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (slicePoly a n).coeff i*(slicePoly b m).coeff j) k]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have ab (i : ℕ) : |(slicePoly a n).coeff i*(slicePoly b m).coeff (k-i)| ≤
      if i<n then A*B else 0 := by
    by_cases h : i<n
    · simp only [sliceCoeff,ite_eq_left h,abs_mul]
      by_cases h' : k-i<m
      · simpa only [ite_eq_left h'] using mul_le_mul (ha i h) (hb _ h') (abs_nonneg _) hA
      · simp [h',mul_nonneg hA hB]
    · simp [sliceCoeff,h]
  apply (sum_le_sum (fun i _ => ab i)).trans
  rw [←sum_filter]
  have filt : (range (k+1)).filter (fun i => i<n)=range (min n (k+1)) := by
    ext i; simp [and_comm]
  rw [filt]; simp [mul_assoc]
end SplineGap.Dual

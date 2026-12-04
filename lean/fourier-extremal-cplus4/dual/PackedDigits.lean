import IntegerConvolution
open Polynomial Finset
namespace SplineGap.Dual
noncomputable def slicePoly (a : ℕ → ℤ) (n : ℕ) : ℤ[X] := ∑ i ∈ range n, monomial i (a i)
theorem sliceCoeff (a : ℕ → ℤ) (n k : ℕ) :
    (slicePoly a n).coeff k = if k<n then a k else 0 := by
  classical
  simp [slicePoly,coeff_monomial,Finsupp.single_apply]
theorem sliceEval (a : ℕ → ℤ) (n : ℕ) (b : ℤ) :
    (slicePoly a n).eval b=∑ k ∈ range n,a k*b^k := by simp [slicePoly,eval_finsetSum]
theorem sliceMulCoeff {n m s : ℕ} (a b : ℕ → ℤ) (hn : n≤s+1) (hm : s<m) :
    ((slicePoly a n)*(slicePoly b m)).coeff s = ∑ i ∈ range n,a i*b (s-i) := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (slicePoly a n).coeff i*(slicePoly b m).coeff j) s]
  simp_rw [sliceCoeff]
  conv_lhs => rw [show s.succ=n+(s+1-n) by omega,Finset.sum_range_add]
  have zero : ∀ i ∈ range (s+1-n), (if n+i<n then a (n+i) else 0)*(if s-(n+i)<m then b (s-(n+i)) else 0)=0 := by
    intro i _; simp
  rw [sum_eq_zero zero,add_zero]
  apply sum_congr rfl
  intro i hi
  simp [mem_range.mp hi,show s-i<m by omega]
end SplineGap.Dual

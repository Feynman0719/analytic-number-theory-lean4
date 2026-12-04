import PackedDigits
open Finset Polynomial
namespace SplineGap.Dual
def packSlice (a : ℕ → ℤ) (B : ℤ) (start len : ℕ) : ℤ :=
  ∑ j ∈ range len, a (start+j)*B^j
theorem packCombine (a : ℕ → ℤ) (B : ℤ) (start len count : ℕ) :
    packSlice a B start (len+count)=packSlice a B start len+
      B^len*packSlice a B (start+len) count := by
  unfold packSlice
  rw [sum_range_add,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [pow_add,Nat.add_assoc]
  ring
theorem packSliceEval (a : ℕ → ℤ) (B : ℤ) (n : ℕ) :
    packSlice a B 0 n=(slicePoly a n).eval B := by simp [packSlice,sliceEval]
end SplineGap.Dual

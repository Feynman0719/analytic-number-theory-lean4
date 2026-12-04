import PolynomialBounds
import BlockPacking
open Finset Polynomial
namespace SplineGap.Dual
def packBase : ℤ := 2^200
attribute [local irreducible] slicePoly packSlice
private theorem limitDiff {x y m : ℤ} (hx : |x|≤m*2^88*2^88)
    (hm : m≤32768) (hy : |y|≤2^199) : |x-y|<packBase := by
  have hh := abs_add_le x (-y)
  rw [←sub_eq_add_neg,abs_neg] at hh
  norm_num [packBase] at hx hy ⊢
  omega
theorem packedWindow (a b c : ℕ → ℤ)
    (ha : ∀ i<32768, |a i|≤2^88) (hb : ∀ i<65536, |b i|≤2^88)
    (hc : ∀ i<131072, |c i|≤2^199)
    (eqn : packSlice a packBase 0 32768 * packSlice b packBase 0 65536 =
      packSlice c packBase 0 131072) (j : ℕ) (hj : j<32768) :
    c (j+32767)=∑ k ∈ range 32768,a k*b (j+32767-k) := by
  let p := slicePoly a 32768
  let q := slicePoly b 65536
  let z := slicePoly c 131072
  have e : p*q=z := by
    apply packedProduct (B:=packBase) (by norm_num [packBase])
    · simpa only [packSliceEval] using eqn
    · intro i
      have ab := coefficientBound 32768 65536 i a b (by norm_num : (0:ℤ)≤2^88) (by norm_num : (0:ℤ)≤2^88) ha hb
      have m : ((min 32768 (i+1):ℕ):ℤ) ≤ 32768 := by exact_mod_cast min_le_left 32768 (i+1)
      have cc : |z.coeff i|≤2^199 := by
        unfold z
        rw [sliceCoeff]
        split_ifs with h
        · exact hc i h
        · norm_num
      have hsmall : |(p*q).coeff i-z.coeff i|<packBase := limitDiff ab m cc
      have hcast : (((p*q).coeff i-z.coeff i).natAbs:ℤ)<(packBase.natAbs:ℤ) := by
        rw [Int.natCast_natAbs,Int.natCast_natAbs,abs_of_pos (by norm_num [packBase] : 0<packBase)]
        exact hsmall
      exact_mod_cast hcast
  have he := congrArg (fun f : ℤ[X] => f.coeff (j+32767)) e
  change ((slicePoly a 32768)*(slicePoly b 65536)).coeff _=(slicePoly c 131072).coeff _ at he
  rw [sliceMulCoeff a b (by omega) (by omega),sliceCoeff,ite_eq_left (by omega : j+32767<131072)] at he
  exact he.symm
end SplineGap.Dual

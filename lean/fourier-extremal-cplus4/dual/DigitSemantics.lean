import RadixBlocks
open Finset
namespace SplineGap.Dual
theorem decodedBound (raw : ℕ → ℕ) (i : ℕ) :
    |decodeBlock raw (2^199) i| ≤ 2^199 := by
  have h := Nat.mod_lt ((raw (i/64))/radix^(i%64)) (by norm_num [radix] : 0<radix)
  have m : ((radixDigit (raw (i/64)) (i%64)):ℤ) < (radix:ℤ) := by exact_mod_cast h
  unfold decodeBlock
  apply abs_le.mpr
  constructor
  · have e : (0:ℤ)≤(radixDigit (raw (i/64)) (i%64):ℤ) := by positivity
    omega
  · norm_num [radix] at m ⊢
    omega
theorem sumPack (a b : ℕ → ℤ) (B : ℤ) (n : ℕ) :
    packSlice (fun k => a k+b k) B 0 n=packSlice a B 0 n+packSlice b B 0 n := by
  simp only [packSlice,add_mul,Finset.sum_add_distrib]
end SplineGap.Dual

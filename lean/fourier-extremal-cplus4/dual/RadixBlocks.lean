import BlockPacking
set_option maxHeartbeats 1800000
namespace SplineGap.Dual
open Finset
def radix : ℕ := 2^200
attribute [local irreducible] radix
def radixDigit (raw i : ℕ) := raw/radix^i%radix
theorem digitSum (raw n : ℕ) :
    (∑ i ∈ range n,radixDigit raw i*radix^i)=raw%radix^n := by
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih => rw [sum_range_succ,ih,Nat.mod_pow_succ]; unfold radixDigit; ring

def biasSum (n : ℕ) : ℤ := ∑ i ∈ range n,(radix:ℤ)^i
def decodeBlock (raw : ℕ → ℕ) (bias : ℤ) (i : ℕ) : ℤ :=
  (radixDigit (raw (i/64)) (i%64):ℤ)-bias
def blockValue (raw : ℕ → ℕ) (bias : ℤ) (j : ℕ) : ℤ :=
  ((raw j%radix^64:ℕ):ℤ)-bias*biasSum 64
theorem encodedBlock (raw : ℕ → ℕ) (bias : ℤ) (j : ℕ) :
    packSlice (decodeBlock raw bias) (radix:ℤ) (j*64) 64=blockValue raw bias j := by
  have arith (j i : ℕ) (hi : i<64) : (j*64+i)/64=j ∧ (j*64+i)%64=i := by omega
  have eval (x n : ℕ) : (∑ i ∈ range n,(radixDigit x i:ℤ)*(radix:ℤ)^i)=((x%radix^n:ℕ):ℤ) := by
    exact_mod_cast digitSum x n
  have extract (x n : ℕ) : (∑ i ∈ range n, ((radixDigit x i:ℤ)-bias)*(radix:ℤ)^i)=
      ((x%radix^n:ℕ):ℤ)-bias*biasSum n := by
    simp only [sub_mul,sum_sub_distrib,eval,biasSum,mul_sum]
  refine Eq.trans (Finset.sum_congr rfl ?_) (extract (raw j) 64)
  intro i hi
  have hi' := arith j i (mem_range.mp hi)
  simp only [decodeBlock,hi'.1,hi'.2]

def chunkValue (raw : ℕ → ℕ) (bias : ℤ) : ℕ → ℕ → ℤ
 | 0, j => blockValue raw bias j
 | d+1, j => chunkValue raw bias d (2*j) +
     ((radix:ℤ)^(2^d*64))*chunkValue raw bias d (2*j+1)
theorem chunksCorrect (raw : ℕ → ℕ) (bias : ℤ) (d j : ℕ) :
    packSlice (decodeBlock raw bias) (radix:ℤ) (j*(2^d*64)) (2^d*64) = chunkValue raw bias d j := by
  induction d generalizing j with
  | zero => simpa [chunkValue] using encodedBlock raw bias j
  | succ d ih =>
    have e := packCombine (decodeBlock raw bias) (radix:ℤ) ((2*j)*(2^d*64)) (2^d*64) (2^d*64)
    rw [show (2*j)*(2^d*64)+(2^d*64)=(2*j+1)*(2^d*64) by ring,ih,ih] at e
    rw [show j*(2^(d+1)*64)=(2*j)*(2^d*64) by ring,show 2^(d+1)*64=2^d*64+2^d*64 by ring]
    exact e
end SplineGap.Dual

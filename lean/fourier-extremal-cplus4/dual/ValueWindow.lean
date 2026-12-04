import ConvProof
import DigitSemantics
open Finset
namespace SplineGap.Dual.Witness
attribute [local irreducible] decodeBlock packSlice chunkValue
private theorem rebase (v : ℕ → ℕ) (s : ℤ) (d : ℕ) :
    packSlice (decodeBlock v s) packBase 0 (2^d*64)=chunkValue v s d 0 := by
  have eqB : (radix:ℤ)=packBase := by norm_num [radix,packBase]
  simpa only [zero_mul,eqB] using chunksCorrect v s d 0
private theorem addLimit {x y : ℤ} (hx : |x| ≤ 2^87) (hy : |y| ≤ 2^87) : |x+y|≤2^88 := by
  have h := abs_add_le x y
  norm_num at hx hy ⊢
  omega
theorem valueWindow (xs : ∀ i<32768, xCheck i=true) (hs : ∀ i<65536,hCheck i=true)
    (j : ℕ) (hj : j<32768) :
    ChirpAC (j+32767)=∑ k ∈ range 32768,XReal k*HReal (j+32767-k) ∧
    ChirpBE (j+32767)=∑ k ∈ range 32768,XImag k*HImag (j+32767-k) ∧
    ChirpBoth (j+32767)=∑ k ∈ range 32768,(XReal k+XImag k)*(HReal (j+32767-k)+HImag (j+32767-k)) := by
  have xr := fun i hi => (of_decide_eq_true (xs i hi)).1
  have xi := fun i hi => (of_decide_eq_true (xs i hi)).2.1
  have hr := fun i hi => (of_decide_eq_true (hs i hi)).1
  have him := fun i hi => (of_decide_eq_true (hs i hi)).2.1
  have widen {x : ℤ} (h : |x|≤2^87) : |x|≤2^88 := h.trans (by norm_num)
  have pxr : packSlice XReal packBase 0 32768=valXr := rebase XRealBlocks _ 9
  have pxi : packSlice XImag packBase 0 32768=valXi := rebase XImagBlocks _ 9
  have phr : packSlice HReal packBase 0 65536=valHr := rebase HRealBlocks _ 10
  have phi : packSlice HImag packBase 0 65536=valHi := rebase HImagBlocks _ 10
  have pac : packSlice ChirpAC packBase 0 131072=valAC := rebase ChirpACBlocks _ 11
  have pbe : packSlice ChirpBE packBase 0 131072=valBE := rebase ChirpBEBlocks _ 11
  have pbo : packSlice ChirpBoth packBase 0 131072=valBoth := rebase ChirpBothBlocks _ 11
  refine ⟨packedWindow XReal HReal ChirpAC (fun i hi => widen (xr i hi)) (fun i hi => widen (hr i hi))
      (fun i _ => decodedBound ChirpACBlocks i) ?_ j hj,packedWindow XImag HImag ChirpBE
      (fun i hi => widen (xi i hi)) (fun i hi => widen (him i hi))
      (fun i _ => decodedBound ChirpBEBlocks i) ?_ j hj,packedWindow (fun i => XReal i+XImag i) (fun i => HReal i+HImag i) ChirpBoth
      (fun i hi => addLimit (xr i hi) (xi i hi)) (fun i hi => addLimit (hr i hi) (him i hi))
      (fun i _ => decodedBound ChirpBothBlocks i) ?_ j hj⟩
  · rw [pxr,phr,pac]; exact exactAC
  · rw [pxi,phi,pbe]; exact exactBE
  · rw [sumPack,sumPack,pxr,pxi,phr,phi,pbo]; exact exactBoth
end SplineGap.Dual.Witness

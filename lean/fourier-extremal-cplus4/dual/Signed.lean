import Aliases
open MeasureTheory Set Real
noncomputable section
namespace SplineGap.Dual
def indexZ (z : ℤ) : ℕ := if 0≤z then z.toNat else (-1-z).toNat

theorem signedReplica (n : ℕ) [NeZero (2*n)] (w : ℕ → ℝ) (z : ℤ) :
    fiberCoeff (2*n) (base n w) z =
      w (principal n (indexZ z)) * aliasRatio n (indexZ z)^2 := by
  let N := 2*n
  let i := (Int.divModEquiv N z).2
  let l := (Int.divModEquiv N z).1
  have hz : l*(N:ℤ)+i.val=z := by
    simpa only [Int.divModEquiv_symm_apply] using (Int.divModEquiv N).symm_apply_apply z
  have hpos : 0<(N:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (2*n))
  have hi : (i.val:ℤ)<N := by exact_mod_cast i.isLt
  have p := replica n w i l
  rw [Int.divModEquiv_symm_apply,hz] at p
  rw [p]
  have modPos : z%(N:ℤ)=i.val := by
    rw [←hz,Int.mul_add_emod_self_right,Int.emod_eq_of_lt (by positivity) hi]
  have modNeg : (-1-z)%(N:ℤ)=(N:ℤ)-1-i.val := by
    have h : -1-z=(-1-l)*(N:ℤ)+((N:ℤ)-1-i.val) := by rw [←hz]; ring
    rw [h,Int.mul_add_emod_self_right,Int.emod_eq_of_lt (by omega) (by omega)]
  by_cases h : 0≤z
  · have k : ((indexZ z:ℕ):ℤ)=z := by simp [indexZ,h]
    have hm : indexZ z % N = i.val := by exact_mod_cast (k ▸ modPos : ((indexZ z:ℕ):ℤ)%(N:ℤ)=i.val)
    have he : principal n (indexZ z) = mirror n i := by unfold principal mirror; rw [hm]
    rw [aliasRatio,he]
    have hk : (indexZ z:ℝ)=z := by exact_mod_cast k
    simp [oddMode,hk]
  · have k : ((indexZ z:ℕ):ℤ)= -1-z := by simp [indexZ,h]; omega
    have hm : indexZ z % N = N-1-i.val := by
      zify [show 1≤N by omega,show i.val≤N-1 by omega]
      simpa only [k] using modNeg
    have he : principal n (indexZ z) = mirror n i := by
      unfold principal mirror
      rw [hm]
      change min (N-1-i.val) (N-1-(N-1-i.val)) = min i.val (N-1-i.val)
      have : N-1-(N-1-i.val)=i.val := by omega
      rw [this,min_comm]
    rw [aliasRatio,he]
    have hk : (indexZ z:ℝ)= -1-z := by exact_mod_cast k
    unfold oddMode
    rw [hk,show 2*(-1-(z:ℝ))+1= -(2*z+1) by ring,div_neg,neg_sq]
end SplineGap.Dual

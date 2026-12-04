import PhaseCoordinates
open Complex Real
noncomputable section
namespace SplineGap.Dual.Witness
def phaseAt (k : ℤ) : GaussianInt := phaseVec ((k%262144).toNat)
def errUnits : ℤ := 1310720
theorem phaseOrigin : phaseVec 0=(denominator,0) := by decide +kernel
theorem lookupError (allH : ∀ i<262144, phaseCheck i=true) (k : ℤ) :
    ‖interpret denominator (phaseAt k)-rotation 32768 k‖≤(errUnits:ℝ)/scale := by
  let m := (k%262144).toNat
  have hm : (m:ℤ)=k%262144 := by simp [m,Int.emod_nonneg]
  have hmi := Int.emod_lt_of_pos k (by norm_num : (0:ℤ)<262144)
  have hi : m<262144 := by omega
  have h := tableControls allH phaseOrigin m hi
  have per := rotationMod 32768 (by decide +kernel) k
  have e : rotation 32768 m=rotation 32768 k := by
    rw [hm]; exact per
  change ‖interpret denominator (phaseVec m)-rotation 32768 k‖ ≤ _
  rw [e] at h
  apply h.trans
  have hl : (m:ℝ) ≤ 262144 := by exact_mod_cast hi.le
  exact (mul_le_mul_of_nonneg_right hl (by norm_num [scale] : 0≤5/scale)).trans (by norm_num [errUnits,scale])
theorem tinyPhase (allH : ∀ i<262144, phaseCheck i=true) (k : ℤ) :
    ‖interpret denominator (phaseAt k)-rotation 32768 k‖≤1/10^15 :=
  (lookupError allH k).trans (by norm_num [errUnits,scale])
end SplineGap.Dual.Witness

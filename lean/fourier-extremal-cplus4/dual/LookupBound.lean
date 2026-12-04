import PhaseLookup
import SincEnvelope
open Real
noncomputable section
namespace SplineGap.Dual.Witness
theorem denominatorCast : (denominator:ℝ)=scale := by
  norm_num [denominator,scale]
theorem sineBracket (h : ∀ i<262144, phaseCheck i=true) (m : ℤ) :
    |((phaseAt m).2:ℝ)/denominator - sin (π/(4*32768)*(m:ℝ))| ≤ (errUnits:ℝ)/denominator := by
  have t := sineProjection _ (lookupError h m)
  rw [←denominatorCast] at t
  exact t
theorem phaseNorm (h : ∀ i<262144,phaseCheck i=true) (m : ℤ) :
    ‖interpret denominator (phaseAt m)‖ ≤ 1+1/10^15 := by
  have e := norm_add_le (interpret denominator (phaseAt m)-rotation 32768 m) (rotation 32768 m)
  rw [sub_add_cancel,rotationNorm] at e
  linarith only [e,tinyPhase h m]
end SplineGap.Dual.Witness

import Mathlib.Analysis.Real.Pi.Bounds
import CertifiedNorms
import CertifiedTail
import PrimeTransfer
open Real MeasureTheory
noncomputable section
namespace SplineGap

def wZero := ∫ t, |W t|
def wFirst := ∫ t, |deriv W t|
def wSecond := ∫ t, |deriv (deriv W) t|
def logDerivative := (2*wFirst + radius*wSecond)/π
def totalDerivative := 4*π*(radius*wZero) + logDerivative
def zeroError := wSecond/(2*π^2) + 2*π*(0.0000000015*logDerivative + 0.00000006*totalDerivative)
def exteriorError := 4*riseBound + 16*radius*(0.000001*T + 0.00000002*riseBound)
theorem zeroErrorBound : zeroError ≤ 0.2071 := by
  have h₀ : wZero ≤ 1.004 := by unfold wZero; linarith [norm0Bound]
  have h₁ : wFirst ≤ 1.404 := by unfold wFirst; linarith [norm1Bound]
  have h₂ : wSecond ≤ 4.071 := by unfold wSecond; linarith [norm2Bound]
  have hp : 3.14 ≤ π := by linarith [Real.pi_gt_d20]
  have hq : π ≤ 3.15 := by linarith [Real.pi_lt_d20]
  have hd : logDerivative ≤ 9 := by
    rw [logDerivative,div_le_iff₀ Real.pi_pos]
    unfold radius
    linarith
  have hw : 0 ≤ radius*wZero := by
    apply mul_nonneg (by norm_num [radius])
    exact integral_nonneg (fun t => abs_nonneg _)
  have hmul := mul_le_mul_of_nonneg_right (show 4*π ≤ 4*3.15 by linarith) hw
  have ht : totalDerivative ≤ 84 := by
    unfold totalDerivative
    unfold radius at *
    linarith
  have hf : wSecond/(2*π^2) ≤ 0.207 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤3.14) hp]
  have he : 0.0000000015*logDerivative + 0.00000006*totalDerivative ≤ 0.000006 := by linarith
  unfold zeroError
  have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ 2*π by positivity)
  linarith

theorem exteriorErrorBound : exteriorError ≤ 0.961629 := by
  have ht : T ≤ 0.021 := certifiedTail.trans (by norm_num [tHi])
  have hb := riseEstimate
  unfold exteriorError radius
  linarith

end SplineGap

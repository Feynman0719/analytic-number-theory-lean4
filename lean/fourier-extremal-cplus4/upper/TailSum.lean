import TailCells
open MeasureTheory Real Set Finset
noncomputable section
namespace SplineGap
def tailCellMass (m : ℕ) := ∫ u in (0:ℝ)..1, max (val 13 (wCoeff m) u) 0
theorem tailFiniteSum :
    T = (1/14) * ∑ j ∈ range 135, tailCellMass (28+j) := by
  let f := fun t : ℝ => rightPart (t/28)
  have hf : Continuous f := rightPartContinuous.comp (continuous_id.div_const 28)
  have hcell (m : ℕ) : (∫ t in (m:ℝ)..(m:ℝ)+1, f t) = tailCellMass m := by
    have e := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 1) f (m:ℝ)
    rw [zero_add,add_comm 1] at e
    rw [←e]
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro u hu
    change max (W ((u+(m:ℝ))/28)) 0 = _
    rw [add_comm u]
    exact congrArg (fun a : ℝ => max a 0) (witnessCell (m:ℤ) hu.1 hu.2)
  have hsum (N : ℕ) : (∫ t in (28:ℝ)..28+N, f t) =
      ∑ j ∈ range N, tailCellMass (28+j) := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hnext := hcell (28+N)
      push_cast at hnext
      rw [Finset.sum_range_succ,←ih,←hnext,intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
      push_cast
      rw [add_assoc]
  have e := hsum 135
  norm_num only [Nat.cast_ofNat, Nat.reduceAdd, show (28:ℝ)+135=163 by norm_num] at e
  rw [tailWindow,←e]
  change _ = (1/14) * ∫ t in (28:ℝ)..163, rightPart (t/28)
  rw [intervalIntegral.integral_comp_div rightPart (by norm_num : (28:ℝ) ≠ 0)]
  norm_num
  ring
end SplineGap

import Reflect
open Real MeasureTheory
namespace SplineGap
noncomputable def absArea (p : List ℚ) := ∫ t in (0:ℝ)..1, |peval p t|
private theorem signedArea (p : List ℚ) :
    (∫ t in (0:ℝ)..1, peval p t) = (qArea p 0:ℝ) := by simpa using areaSound p 0

theorem absUpper (p : List ℚ) (d : ℕ) : absArea p ≤ ((2*certifyArea p d-qArea p 0:ℚ):ℝ) := by
  have he : absArea p = 2*positiveArea p - qArea p 0 := by
    rw [←signedArea,positiveArea,←intervalIntegral.integral_const_mul,
      ←intervalIntegral.integral_sub]
    · apply intervalIntegral.integral_congr
      intro t _
      dsimp
      cases le_total 0 (peval p t) with
      | inl h => rw [abs_of_nonneg h,max_eq_left h]; ring
      | inr h => rw [abs_of_nonpos h,max_eq_right h]; ring
    · exact (continuous_const.mul ((pevalContinuous p).max continuous_const)).intervalIntegrable _ _
    · exact (pevalContinuous p).intervalIntegrable _ _
  rw [he]
  push_cast
  linarith [certifySound d p]

def absFloor (p : List ℚ) (d : ℕ) : ℚ :=
  let r := rangeBox p
  if 0≤r.1 ∨ r.2≤0 then |qArea p 0| else
    match d with
    | 0 => |qArea p 0|
    | k+1 => (absFloor (affine 0 (1/2) p) k + absFloor (affine (1/2) (1/2) p) k)/2
private theorem floorBasic (p : List ℚ) : |(qArea p 0:ℝ)| ≤ absArea p := by
  rw [←signedArea]
  exact intervalIntegral.abs_integral_le_integral_abs (by norm_num)
private theorem halfAbs (p : List ℚ) : absArea p =
    (absArea (affine 0 (1/2) p)+absArea (affine (1/2) (1/2) p))/2 := by
  let f := fun x => |peval p x|
  have hc : Continuous f := (pevalContinuous p).abs
  have hu (a : ℚ) : absArea (affine a (1/2) p) = 2 * ∫ x in (a:ℝ)..a+1/2, f x := by
    unfold absArea
    simp_rw [affineSpec]
    change (∫ x in (0:ℝ)..1, f ((a:ℝ)+((1/2:ℚ):ℝ)*x)) = _
    simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    simp_rw [add_comm (a:ℝ)]
    rw [intervalIntegral.integral_comp_mul_add f (by norm_num : (1/2:ℝ)≠0)]
    norm_num
  rw [hu,hu]
  norm_num
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0:ℝ)) (b := 1/2) (c := 1)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  change (∫ x in (0:ℝ)..1, f x) = _
  linarith
theorem floorSound (d : ℕ) (p : List ℚ) : (absFloor p d:ℝ) ≤ absArea p := by
  induction d generalizing p with
  | zero =>
    rw [absFloor]
    split <;> simpa only [Rat.cast_abs] using floorBasic p
  | succ k ih =>
    rw [absFloor]
    split
    · simpa only [Rat.cast_abs] using floorBasic p
    · rw [halfAbs]
      push_cast
      linarith [ih (affine 0 (1/2) p),ih (affine (1/2) (1/2) p)]
end SplineGap

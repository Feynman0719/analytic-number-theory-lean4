import ZPoly
import AbsCheck

open MeasureTheory
namespace SplineGap

private def ratCoeffs (p : List ℤ) : List ℚ := p.map Int.cast

-- Multiply the coefficients on each half interval by 2 to the original degree.
private def halfCoeffs (right : Bool) : List ℤ → List ℤ
  | [] => []
  | a :: p =>
    let q := halfCoeffs right p
    zadd [a * 2 ^ p.length] (zadd (if right then q else []) (0 :: q))

private theorem halfCoeffs_spec (right : Bool) (p : List ℤ) (x : ℝ) :
    zval (halfCoeffs right p) x =
      (2 : ℝ) ^ (p.length - 1) * zval p (((if right then 1 else 0) + x) / 2) := by
  induction p with
  | nil => simp [halfCoeffs, zval]
  | cons a p ih =>
    cases p with
    | nil => cases right <;> simp [halfCoeffs, zadd, zval]
    | cons b p =>
      rw [halfCoeffs, zaddSpec, zaddSpec]
      cases right <;>
        simp only [Bool.false_eq_true, ite_false, ite_true, zval, Int.cast_zero,
          Int.cast_mul, Int.cast_pow, Int.cast_ofNat, List.length_cons,
          Nat.add_one_sub_one] at ih ⊢ <;>
        rw [ih, pow_succ] <;> ring

private def halfScale (p : List ℤ) : ℚ := 2 ^ (p.length - 1)

private theorem halfAbsCoeffs (right : Bool) (p : List ℤ) :
    absArea (ratCoeffs (halfCoeffs right p)) =
      (halfScale p : ℝ) * absArea
        (affine (if right then 1/2 else 0) (1/2) (ratCoeffs p)) := by
  unfold absArea
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [ratCoeffs, ← zval_eq, affineSpec, ← zval_eq, halfCoeffs_spec,
    halfScale, Rat.cast_pow, Rat.cast_ofNat, abs_mul]
  rw [abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (p.length - 1))]
  congr 2
  cases right <;> norm_num <;> ring

private def baseLower (p : List ℤ) : ℚ := |qArea (ratCoeffs p) 0|
private def baseUpper (p : List ℤ) : ℚ :=
  2 * certifyArea (ratCoeffs p) 0 - qArea (ratCoeffs p) 0

/-- Bounds for the absolute integral. Each split uses a common dyadic
denominator, so the polynomial coefficients stay integral during recursion. -/
def integerAreaBounds (p : List ℤ) (depth : ℕ) : ℚ × ℚ :=
  let box := rangeBox (ratCoeffs p)
  if 0 ≤ box.1 ∨ box.2 ≤ 0 then (baseLower p, baseUpper p) else
    match depth with
    | 0 => (baseLower p, baseUpper p)
    | d+1 =>
      let left := integerAreaBounds (halfCoeffs false p) d
      let right := integerAreaBounds (halfCoeffs true p) d
      let scale := 2 * halfScale p
      ((left.1 + right.1) / scale, (left.2 + right.2) / scale)

theorem integerAreaBounds_sound (p : List ℤ) (d : ℕ) :
    ((integerAreaBounds p d).1 : ℝ) ≤ absArea (ratCoeffs p) ∧
      absArea (ratCoeffs p) ≤ ((integerAreaBounds p d).2 : ℝ) := by
  have base (p : List ℤ) :
      (baseLower p : ℝ) ≤ absArea (ratCoeffs p) ∧
        absArea (ratCoeffs p) ≤ (baseUpper p : ℝ) :=
    ⟨by simpa [baseLower, absFloor] using floorSound 0 (ratCoeffs p), absUpper _ 0⟩
  induction d generalizing p with
  | zero =>
    rw [integerAreaBounds]
    split <;> exact base p
  | succ d ih =>
    rw [integerAreaBounds]
    split
    · exact base p
    · have left := ih (halfCoeffs false p)
      have right := ih (halfCoeffs true p)
      rw [halfAbsCoeffs] at left right
      have hp : (0 : ℝ) < (halfScale p : ℝ) := by simp [halfScale]
      have hs : (0 : ℝ) < 2 * (halfScale p : ℝ) := by positivity
      simp only [Bool.false_eq_true, ite_false, ite_true] at left right
      simp only [Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_ofNat]
      rw [halfAbs]
      constructor
      · apply (div_le_iff₀ hs).2
        nlinarith only [left.1, right.1]
      · apply (le_div_iff₀ hs).2
        nlinarith only [left.2, right.2]

end SplineGap

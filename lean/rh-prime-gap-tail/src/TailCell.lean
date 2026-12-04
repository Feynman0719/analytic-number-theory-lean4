import TailGreen
open Real
namespace PrimeTail

/-- A Green sum on one cell has the form L z + R q/z, where q ≤ z ≤ 1.
The two coefficients below interpolate its endpoint values. -/
theorem cell_interpolation {L R z r B : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hz : r^2 ≤ z) (hz1 : z ≤ 1) (hB : 0 ≤ B)
    (hleft : B*(1+r^2)/(2*r) ≤ L + R*r^2)
    (hright : B*(1+r^2)/(2*r) ≤ L*r^2 + R) : B ≤ L*z + R*r^2/z := by
  have hzpos : 0 < z := lt_of_lt_of_le (by positivity) hz
  have hq : 0 < 1-r^2 := by nlinarith [mul_pos hr (sub_pos.mpr hr1)]
  have hq' : 0 < 1-r^4 := by nlinarith [mul_pos hq (by positivity : 0 < 1+r^2)]
  let A := (z^2-r^4)/(z*(1-r^4))
  let D := r^2*(1-z^2)/(z*(1-r^4))
  have hA : 0 ≤ A := by
    apply div_nonneg _ (mul_pos hzpos hq').le
    nlinarith [mul_nonneg (sub_nonneg.mpr hz) (by positivity : 0 ≤ z+r^2)]
  have hD : 0 ≤ D := by
    apply div_nonneg _ (mul_pos hzpos hq').le
    apply mul_nonneg (sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hz1) (by positivity : 0 ≤ 1+z)]
  have he : A*(L+R*r^2)+D*(L*r^2+R) = L*z+R*r^2/z := by
    dsimp [A,D]; field_simp; ring
  have hs : (A+D)*((1+r^2)/(2*r)) = (z^2+r^2)/(2*r*z) := by
    dsimp [A,D]; field_simp; ring
  have hone : 1 ≤ (z^2+r^2)/(2*r*z) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith [sq_nonneg (z-r)]
  rw [← he]
  calc
    B ≤ B*((z^2+r^2)/(2*r*z)) := le_mul_of_one_le_right hB hone
    _ = A*(B*(1+r^2)/(2*r)) + D*(B*(1+r^2)/(2*r)) := by rw [← hs]; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hleft hA)
      (mul_le_mul_of_nonneg_left hright hD)

end PrimeTail

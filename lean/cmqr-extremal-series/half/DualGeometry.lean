import Instance
import Mathlib.Analysis.Real.Pi.Bounds
open Real
noncomputable section
namespace CMQR
def chord (u : ℝ) := 1+u/6+3*u^2/40+5*u^3/112

private theorem chordDeriv (x : ℝ) :
    HasDerivAt (fun t => sin t * chord ((sin t)^2))
      (cos x * (1+(sin x)^2/2+3*(sin x)^4/8+5*(sin x)^6/16)) x := by
  have h := Real.hasDerivAt_sin x
  have d := ((h.add ((h.pow 3).div_const 6)).add (((h.pow 5).const_mul 3).div_const 40)).add
    (((h.pow 7).const_mul 5).div_const 112)
  convert d using 1
  · funext t; dsimp [chord]; ring
  · norm_num; ring

theorem chordBound (x : ℝ) : sin x ^2 * chord (sin x ^2)^2 ≤ x^2 := by
  let f := fun t => sin t * chord ((sin t)^2)
  let d := fun t => cos t * (1+(sin t)^2/2+3*(sin t)^4/8+5*(sin t)^6/16)
  have bd (t : ℝ) : |d t| ≤ 1 := by
    have cs : cos t ^2 = 1-sin t ^2 := by linarith [sin_sq_add_cos_sq t]
    have hsq : d t ^2 ≤ 1 := by
      unfold d; rw [mul_pow,cs]
      have eq : 1-(1-sin t^2)*(1+sin t^2/2+3*sin t^4/8+5*sin t^6/16)^2 =
        sin t^8 * (35/64 + 7*sin t^2/32+35*sin t^4/256+25*sin t^6/256) := by ring
      linarith [show 0 ≤ sin t^8 * (35/64 + 7*sin t^2/32+35*sin t^4/256+25*sin t^6/256) by positivity]
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg (d t-1),sq_nonneg (d t+1)]
  have lip : LipschitzWith 1 f := lipschitzWith_of_nnNorm_deriv_le
    (fun t => (chordDeriv t).differentiableAt) (fun t => by
      change ‖deriv f t‖ ≤ (1:ℝ); rw [(chordDeriv t).deriv]; exact bd t)
  have z : f 0 = 0 := by simp [f]
  have b := lip.dist_le_mul x 0
  rw [z,Real.dist_eq,Real.dist_eq,sub_zero,sub_zero] at b
  norm_num at b
  have h := sq_le_sq.mpr b
  simpa only [f,mul_pow] using h
end CMQR

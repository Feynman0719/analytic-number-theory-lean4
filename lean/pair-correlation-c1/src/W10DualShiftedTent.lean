module

public import W10DualTentTransform

@[expose] public section
namespace W10DualShiftedTent
open MeasureTheory intervalIntegral Real

theorem sine_zero (d w : ℝ) :
    (∫ x in -d..d, max 0 (1-|x|/d) * sin (w*x)) = 0 := by
  let f := fun x : ℝ => max 0 (1-|x|/d) * sin (w*x)
  have odd : ∀ x, f (-x) = -f x := by intro x; simp [f]
  have h := integral_comp_neg (a:=-d) (b:=d) f
  simp_rw [odd, neg_neg, intervalIntegral.integral_neg] at h
  change (∫ x in -d..d, f x) = 0
  linarith

/-- Real part of the characteristic coefficient of the translated tent.
All frequencies are allowed. -/
theorem cosine (d w t : ℝ) (hd : 0<d) :
    (∫ x in -d..d, max 0 (1-|x|/d) * cos (w*(t+x))) =
      d * sinc (w*d/2)^2 * cos (w*t) := by
  let b := fun x : ℝ => max 0 (1-|x|/d)
  have contc : Continuous (fun x : ℝ => (b x*cos (w*x))*cos (w*t)) := by dsimp [b]; fun_prop
  have conts : Continuous (fun x : ℝ => (b x*sin (w*x))*sin (w*t)) := by dsimp [b]; fun_prop
  have eqn (x : ℝ) : b x * cos (w*(t+x)) =
      (b x*cos (w*x))*cos (w*t) - (b x*sin (w*x))*sin (w*t) := by
    rw [mul_add, cos_add]; ring
  change (∫ x in -d..d, b x *cos (w*(t+x))) = _
  simp_rw [eqn]
  rw [intervalIntegral.integral_sub (contc.intervalIntegrable _ _) (conts.intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
  dsimp only [b]
  rw [W10DualTentTransform.tent_cosine d hd w, sine_zero, zero_mul, sub_zero]

end W10DualShiftedTent

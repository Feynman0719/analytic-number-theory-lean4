module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory intervalIntegral Real
namespace W10DualTentTransform
noncomputable section

/-- The one-sided triangular density integrated against the cosine angular frequency. -/
theorem half_cos {d : ℝ} (hd : 0 < d) (w : ℝ) (hw : w ≠ 0) :
    (∫ x in (0:ℝ)..d, (1-x/d)*cos (w*x)) = (1-cos (w*d))/(d*w^2) := by
  let primitive := fun x : ℝ => (1-x/d)*sin (w*x)/w - cos (w*x)/(d*w^2)
  have diff (x : ℝ) : HasDerivAt primitive ((1-x/d)*cos (w*x)) x := by
    have hu := (hasDerivAt_id x).const_mul w
    have hv := (hasDerivAt_const x (1:ℝ)).sub ((hasDerivAt_id x).div_const d)
    convert ((hv.mul (Real.hasDerivAt_sin _ |>.comp x hu)).div_const w).sub
      ((Real.hasDerivAt_cos _ |>.comp x hu).div_const (d*w^2)) using 1
    · rfl
    · dsimp
      field_simp
      ring
  rw [integral_eq_sub_of_hasDerivAt (f:=primitive) (fun x _ => diff x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [primitive, hd.ne']
  ring

theorem tent_even_integral (f : ℝ → ℝ) (hf : Continuous f) (he : Function.Even f)
    (d : ℝ) : (∫ x in -d..d, f x) = 2*(∫ x in 0..d, f x) := by
  have symm : (∫ x in -d..0, f x) = ∫ x in 0..d, f x := by
    calc _ = ∫ x in -d..0, f (-x) := integral_congr (fun x _ => (he x).symm)
         _ = _ := by rw [integral_comp_neg]; simp
  rw [← integral_add_adjacent_intervals (hf.intervalIntegrable _ 0) (hf.intervalIntegrable 0 _), symm]
  ring

/-- Fourier cosine coefficient of the actual compact tent, including the zero mode. -/
theorem tent_cosine (d : ℝ) (hd : 0 < d) (w : ℝ) :
    (∫ x in -d..d, max 0 (1-|x|/d) * cos (w*x)) = d * sinc (w*d/2)^2 := by
  let f := fun x : ℝ => max 0 (1-|x|/d) * cos (w*x)
  have he : Function.Even f := by
    intro x
    simp [f]
  rw [tent_even_integral f (by dsimp [f]; fun_prop) he d]
  have eqI : (∫ x in (0:ℝ)..d, f x) = ∫ x in (0:ℝ)..d, (1-x/d)*cos (w*x) := by
    apply integral_congr
    intro x hx
    rw [Set.uIcc_of_le hd.le] at hx
    simp only [f, abs_of_nonneg hx.1, max_eq_right (sub_nonneg.mpr
      ((div_le_one hd).mpr hx.2))]
  rw [eqI]
  by_cases hw : w = 0
  · subst w
    simp only [zero_mul, cos_zero, mul_one, zero_div, sinc_zero, one_pow]
    rw [integral_sub (f:=fun _ : ℝ => (1:ℝ)) (g:=fun x : ℝ => x/d) (continuous_const.intervalIntegrable _ _)
      ((show Continuous (fun x : ℝ => x/d) by fun_prop).intervalIntegrable _ _), intervalIntegral.integral_const,
      intervalIntegral.integral_div, integral_id]
    simp
    field_simp
    ring
  rw [half_cos hd w hw, sinc_of_ne_zero (by positivity : w*d/2 ≠ 0),
    div_pow, sin_sq_eq_half_sub, show 2 * (w*d/2) = w*d by ring]
  field_simp

end
end W10DualTentTransform

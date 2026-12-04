module

public import W10DualRealBounds

@[expose] public section

namespace W10DualRealBounds

open W10DualFixedPoint

private theorem scale_pos : (0:ℝ) < (scale : ℝ) := by norm_num [scale]

def nextZ (z : ℤ) : ℤ := 2*z*z/scale - scale

theorem next_bounded (z : ℤ) (hz : -scale ≤ z ∧ z ≤ scale) :
    -scale ≤ nextZ z ∧ nextZ z ≤ scale := by
  have hs : (0:ℤ) < scale := by decide
  have hn : (0:ℤ) ≤ 2*z*z := by nlinarith [sq_nonneg z]
  have hp : 0 ≤ (2*z*z)/scale := Int.ediv_nonneg hn hs.le
  have hr := Int.emod_nonneg (2*z*z) (ne_of_gt hs)
  have hi := Int.mul_ediv_add_emod (2*z*z) scale
  have hzsq : z*z ≤ scale*scale := by nlinarith [mul_nonneg (sub_nonneg.mpr hz.2) (show 0 ≤ scale+z by linarith [hz.1])]
  have he : ((2*z*z)/scale)*scale ≤ (2*scale)*scale := by nlinarith only [hi,hr,hzsq]
  have he' : (2*z*z)/scale ≤ 2*scale := (mul_le_mul_iff_left₀ hs).1 (by simpa [mul_comm] using he)
  unfold nextZ
  omega

theorem ratio_abs_le_one (z : ℤ) (hz : -scale ≤ z ∧ z ≤ scale) :
    |(z : ℝ)/(scale : ℝ)| ≤ 1 := by
  apply abs_le.mpr
  constructor
  · apply (le_div_iff₀ scale_pos).mpr
    simpa using (show - (scale : ℝ) ≤ (z:ℝ) by exact_mod_cast hz.1)
  · apply (div_le_iff₀ scale_pos).mpr
    simpa using (show (z:ℝ) ≤ (scale : ℝ) by exact_mod_cast hz.2)

theorem next_rounding (z : ℤ) :
    |(2*((z:ℝ)/(scale:ℝ))^2-1) - ((nextZ z : ℤ) : ℝ)/(scale:ℝ)| ≤ 1/(scale:ℝ) := by
  have hs : (0:ℤ) < scale := by decide
  have hn := int_rounding (2*z*z) scale hs
  let u : ℝ := (((2*z*z)/scale : ℤ) : ℝ)
  have ho :
      (2*((z:ℝ)/(scale:ℝ))^2-1) - ((nextZ z : ℤ) : ℝ)/(scale:ℝ)
        = ((((2*z*z : ℤ):ℝ)/(scale:ℝ))-u)/(scale:ℝ) := by
    unfold nextZ u
    push_cast
    field_simp [ne_of_gt scale_pos]
    ring
  rw [ho, abs_div, abs_of_pos scale_pos, abs_of_nonneg hn.1]
  exact div_le_div_of_nonneg_right hn.2.le scale_pos.le

/-- The propagated bound refers to exactly the Int state used by each
fixedCos table entry, with no independent interval table as a premise. -/
theorem iteration_error (n : ℕ) (z : ℤ) (x e : ℝ)
    (hz : -scale ≤ z ∧ z ≤ scale)
    (hx : |Real.cos x - (z:ℝ)/(scale:ℝ)| ≤ e) :
    |Real.cos (2^n*x) - ((liftAngle n z : ℤ):ℝ)/(scale:ℝ)| ≤
      4^n*e + (4^n-1)*(1/(scale:ℝ))/3 := by
  induction n generalizing z x e with
  | zero => simpa [liftAngle] using hx
  | succ n ih =>
    have hn := cos_step (ratio_abs_le_one z hz) hx (next_rounding z)
    have hh := ih (nextZ z) (2*x) _ (next_bounded z hz) hn
    have he : (2:ℝ)^(n+1)*x=2^n*(2*x) := by ring
    rw [he, pow_succ, liftAngle]
    change |Real.cos (2^n*(2*x)) - ((liftAngle n (nextZ z) : ℤ):ℝ)/(scale:ℝ)| ≤ _
    linarith

end W10DualRealBounds

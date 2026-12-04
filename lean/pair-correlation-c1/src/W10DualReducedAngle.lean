module

public import PCMachin
public import W10DualRoundedIteration

@[expose] public section

namespace W10DualRealBounds

open W10DualFixedPoint

/-- Real accuracy of the 30 doublings, after the (rational) seed-rounding and
range checks. These two hypotheses only compare rationals when t=2j/N. -/
theorem half_period_enclosure (t : ℝ) (h₀ : 0 ≤ t) (h₁ : t ≤ 1) (z : ℤ)
    (hz : -scale ≤ z ∧ z ≤ scale)
    (hseed : |(1-(t*(314159265358979323846/10^20)/(2^30))^2/2)
                - (z:ℝ)/(scale:ℝ)| ≤ 1/(scale:ℝ)) :
    |Real.cos (t*Real.pi) - ((liftAngle 30 z:ℤ):ℝ)/(scale:ℝ)| ≤ 1/10^16 := by
  let K : ℝ := 2^30
  let D : ℝ := 10^20
  let p : ℝ := 314159265358979323846 / D
  let x := t*Real.pi/K
  let y := t*p/K
  have hK : 0 < K := by norm_num [K]
  have hD : 0 < D := by norm_num [D]
  have hS : (0:ℝ)<(scale:ℝ) := by norm_num [scale]
  have hπlo : p ≤ Real.pi := by
    have h := PCMachin.pi_lower.le
    norm_num [p,D] at h ⊢ ; linarith
  have hπhi : Real.pi - p ≤ 1/D := by
    have h := PCMachin.pi_upper.le
    norm_num [p,D] at h ⊢ ; linarith
  have hp : 0 ≤ p := by norm_num [p,D]
  have hx : |x| ≤ 4/K := by
    rw [abs_of_nonneg (show 0 ≤ x by dsimp [x]; positivity)]
    dsimp [x]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_right h₁ Real.pi_pos.le).trans (by simpa using Real.pi_lt_four.le))
      hK.le
  have hy : |y| ≤ 4/K := by
    rw [abs_of_nonneg (show 0 ≤ y by dsimp [y]; positivity)]
    dsimp [y]
    apply div_le_div_of_nonneg_right _ hK.le
    have hu := mul_le_mul_of_nonneg_right h₁ hp
    nlinarith [Real.pi_lt_four]
  have hxy : |x-y| ≤ 1/(D*K) := by
    have he : x-y = (t*(Real.pi-p))/K := by dsimp [x,y]; ring
    rw [he,abs_of_nonneg (div_nonneg (mul_nonneg h₀ (sub_nonneg.mpr hπlo)) hK.le)]
    rw [show 1/(D*K) = (1/D)/K by ring]
    apply div_le_div_of_nonneg_right _ hK.le
    have h := mul_le_mul_of_nonneg_right h₁ (sub_nonneg.mpr hπlo)
    exact (by simpa only [one_mul] using h : t * (Real.pi - p) ≤ Real.pi - p).trans hπhi
  have hx1 : |x|≤1 := hx.trans (by norm_num [K])
  have hbase := initial_error hK hS hD hx hy hx1 hxy hseed
  have hfinal := iteration_error 30 z x _ hz hbase
  have he : (2:ℝ)^30 * x = t*Real.pi := by dsimp [x,K]; ring
  rw [he] at hfinal
  exact hfinal.trans (by norm_num [K,D,scale])

end W10DualRealBounds

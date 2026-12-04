module

public import PCMachin
public import W10GridOrder

@[expose] public section
open W10DualFixedPoint
namespace W10GridSound
noncomputable section

theorem factor_upper (n r s : ℕ) (hn : 0<n) (hr : 0<r) (hs : 0<s)
    (z : ℤ) (hc : (z:ℝ) - (err:ℝ) ≤ (scale:ℝ)*Real.cos (phase n r)) :
    (1/(s:ℝ)*Real.sinc (Real.pi*(r:ℝ)/(n:ℝ))^2)*(fden r s : ℝ) ≤
    (fnum n z:ℝ) := by
  let x : ℝ := Real.pi*(r:ℝ)/(n:ℝ)
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  have hr' : 0<(r:ℝ) := by exact_mod_cast hr
  have hs' : 0<(s:ℝ) := by exact_mod_cast hs
  have hx : 0<x := div_pos (mul_pos Real.pi_pos hr') hn'
  have hx2 : phase n r = 2*x := by dsimp [phase,x]; ring
  have hS : (0:ℝ) ≤ (scale:ℝ) := by norm_num [scale]
  have hp : (piFloor:ℝ) ≤ (piDen:ℝ)*Real.pi := by
    have := PCMachin.pi_lower
    norm_num [piFloor,piDen] at * ; linarith
  have hT : (0:ℝ) ≤ (piFloor:ℝ)/Real.pi := by
    exact div_nonneg (by norm_num [piFloor]) Real.pi_pos.le
  have hdiv : (piFloor:ℝ)/Real.pi ≤ (piDen:ℝ) := (div_le_iff₀ Real.pi_pos).mpr hp
  have hsq := pow_le_pow_left₀ (mul_nonneg hn'.le hT) (mul_le_mul_of_nonneg_left hdiv hn'.le) 2
  have hpos : 0 ≤ 1 - Real.cos (phase n r) := sub_nonneg.mpr (Real.cos_le_one _)
  have hsin : 2*(Real.sin x)^2 = 1-Real.cos (phase n r) := by
    rw [hx2,Real.cos_two_mul]
    nlinarith [Real.sin_sq_add_cos_sq x]
  calc
    _ = 4*(Real.sin x)^2*(scale:ℝ)*((n:ℝ)*((piFloor:ℝ)/Real.pi))^2 := by
      change (1/(s:ℝ)*Real.sinc x^2)*_ = _
      rw [Real.sinc_of_ne_zero hx.ne']
      dsimp [fden,x]
      push_cast
      field_simp [hn'.ne',hr'.ne',hs'.ne',Real.pi_ne_zero] ; ring
    _ = (2*(1-Real.cos (phase n r))*(scale:ℝ))*((n:ℝ)*((piFloor:ℝ)/Real.pi))^2 := by rw [← hsin]; ring
    _ ≤ (2*(1-Real.cos (phase n r))*(scale:ℝ))*((n:ℝ)*(piDen:ℝ))^2 :=
      mul_le_mul_of_nonneg_left hsq (by positivity)
    _ ≤ (2*((scale:ℝ)-(z:ℝ)+(err:ℝ)))*((n:ℝ)*(piDen:ℝ))^2 :=
      mul_le_mul_of_nonneg_right (by linarith only [hc]) (sq_nonneg _)
    _ = _ := by simp [fnum]

end
end W10GridSound

module

public import W10DualCellDefs

@[expose] public section
noncomputable section
namespace W10DualCells
private theorem mass_cast (m a b c : ℕ) (h : m*a=b*c) :
    (m:ℝ)*(a:ℝ)=(b:ℝ)*(c:ℝ) := by exact_mod_cast h
theorem mass20 :
    W10DualModes.unscaled (weight (N:=400) W8Dual.atoms20 200000000000)
      (weight (N:=400) W8Dual.knots20 200000000000) (1/20) 0 / 20 =
      13200964896831 / 10000000000000 := by
  have hz := zero_mode (p:=20) (s:=20) (den:=200000000000) W8Dual.atoms20 W8Dual.knots20 (by decide)
      (by decide) (by decide) reflected20.1 reflected20.2
  norm_num only [Nat.cast_ofNat] at hz
  rw [hz]
  have hm : (W8Dual.massNumerator W8Dual.atoms20 W8Dual.knots20 20:ℝ) *
      10000000000000 = 13200964896831 * (20 * 20 * 200000000000) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using mass_cast _ _ _ _ W8Dual.grid20_origin_mass
  generalize W8Dual.massNumerator _ _ _ = m at hm ⊢
  norm_num at hm ⊢
  linarith

theorem mass24 :
    W10DualModes.unscaled (weight (N:=384) W8Dual.atoms24 160000000000)
      (weight (N:=384) W8Dual.knots24 160000000000) (1/16) 0 / 24 =
      6758556944361 / 5120000000000 := by
  have hz := zero_mode (p:=24) (s:=16) (den:=160000000000) W8Dual.atoms24 W8Dual.knots24 (by decide)
      (by decide) (by decide) reflected24.1 reflected24.2
  norm_num only [Nat.cast_ofNat] at hz
  rw [hz]
  have hm : (W8Dual.massNumerator W8Dual.atoms24 W8Dual.knots24 16:ℝ) *
      5120000000000 = 6758556944361 * (24 * 16 * 160000000000) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using mass_cast _ _ _ _ W8Dual.grid24_origin_mass
  generalize W8Dual.massNumerator _ _ _ = m at hm ⊢
  norm_num at hm ⊢
  linarith

end W10DualCells

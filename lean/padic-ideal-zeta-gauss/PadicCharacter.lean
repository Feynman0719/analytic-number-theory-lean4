import PadicShell
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! The complex character of the p-adic field constructed from compatible residue characters. -/

open MeasureTheory
namespace PadicMass
noncomputable section
variable {p : ℕ} [Fact p.Prime]
def residueChar (k : ℕ) (y : ℤ_[p]) : ℂ := ZMod.stdAddChar (modPow p k y)
theorem raise_level (k d : ℕ) (y : ℤ_[p]) :
    residueChar (k+d) ((p : ℤ_[p])^d*y) = residueChar k y := by
  let a := (modPow p (k+d) y).val
  have large : modPow p (k+d) y = (a : ZMod (p^(k+d))) := (ZMod.natCast_zmod_val _).symm
  have small : modPow p k y = (a : ZMod (p^k)) := by
    rw [← PadicInt.cast_toZModPow k (k+d) (by omega) y]
    change ZMod.cast (modPow p (k+d) y) = _
    rw [large,ZMod.cast_natCast (pow_dvd_pow p (by omega : k ≤ k+d))]
  unfold residueChar
  rw [map_mul,map_pow,map_natCast,large,small]
  have formula (N : ℕ) [NeZero N] (z : ℕ) :
      ZMod.stdAddChar (z : ZMod N) = Complex.exp (2*Real.pi*Complex.I*z/N) :=
    ZMod.toCircle_natCast z
  rw [← Nat.cast_pow,← Nat.cast_mul,formula,formula]
  congr 1
  push_cast
  rw [pow_add]
  have hp : (p:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  field_simp

def standard (b : ℚ_[p]) : ℂ := residueChar (depth b) (numerator b)

theorem depth_le {b : ℚ_[p]} {k : ℕ} (h : ‖b‖ ≤ (p:ℝ)^k) : depth b ≤ k := by
  by_cases e : depth b = 0
  · simp [e]
  rw [norm_at_depth e] at h
  exact (pow_right_strictMono₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt : (1:ℝ)<p)).le_iff_le.mp h

theorem standard_fraction (k : ℕ) (y : ℤ_[p]) :
    standard ((y : ℚ_[p]) / (p:ℚ_[p])^k) = residueChar k y := by
  let b := (y : ℚ_[p]) / (p:ℚ_[p])^k
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hpr : 0 < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have h : depth b ≤ k := depth_le (by
    dsimp [b];rw [norm_div,norm_pow,Padic.norm_p,inv_pow,div_inv_eq_mul]
    exact mul_le_of_le_one_left (by positivity) (PadicInt.norm_le_one y))
  let d := k - depth b
  have e : depth b + d = k := Nat.add_sub_of_le h
  have lift : (p:ℤ_[p])^d * numerator b = y := by
    apply Subtype.ext
    change (p:ℚ_[p])^d * ((p:ℚ_[p])^depth b * b) = _
    rw [← mul_assoc,← pow_add,add_comm d,e]
    dsimp [b]; field_simp
  change residueChar (depth b) (numerator b) = _
  rw [← raise_level (depth b) d (numerator b),e,lift]

theorem in_ball (k : ℕ) (b : ℚ_[p]) (hk : depth b ≤ k) :
    ‖(p:ℚ_[p])^k * b‖ ≤ 1 := by
  have hpr : 1 ≤ (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_le
  rw [norm_mul,norm_pow,Padic.norm_p,inv_pow,inv_mul_le_one₀ (by positivity)]
  exact (depth_bound b).trans (pow_le_pow_right₀ hpr hk)

theorem standard_mul (b : ℚ_[p]) (w : ℤ_[p]) :
    standard (b*(w:ℚ_[p])) = residueChar (depth b) (numerator b*w) := by
  convert standard_fraction (depth b) (numerator b*w) using 2
  change b*(w:ℚ_[p]) = ((p:ℚ_[p])^depth b*b*w)/(p:ℚ_[p])^depth b
  have hp : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  field_simp

def character : AddChar ℚ_[p] ℂ where
  toFun := standard
  map_zero_eq_one' := by rw [show (0 : ℚ_[p]) = (0 : ℤ_[p]) / (p:ℚ_[p])^0 by simp,standard_fraction]; unfold residueChar; rw [map_zero,AddChar.map_zero_eq_one]
  map_add_eq_mul' b c := by
    let k := max (depth b) (depth c)
    let x : ℤ_[p] := ⟨_,in_ball k b (le_max_left ..)⟩
    let y : ℤ_[p] := ⟨_,in_ball k c (le_max_right ..)⟩
    have hp : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
    have hx : (x:ℚ_[p])/(p:ℚ_[p])^k = b := by change _^k*b/_=b;field_simp
    have hy : (y:ℚ_[p])/(p:ℚ_[p])^k = c := by change _^k*c/_=c;field_simp
    rw [← hx,← hy,← add_div,← PadicInt.coe_add,standard_fraction,standard_fraction,standard_fraction]
    simp [residueChar,ZMod.stdAddChar.map_add_eq_mul]

theorem conductor (b : ℚ_[p]) (x : ℤ_[p]) :
    (∀ y : ℤ_[p], character (p := p) (b * ((x*y : ℤ_[p]) : ℚ_[p])) = 1) ↔
      x ∈ (layerIdeal p (depth b)).val := by
  have coeff : IsUnit (modPow p (depth b) (numerator b)) := by
    by_cases h : depth b = 0
    · generalize numerator b = u
      rw [h]
      have : Subsingleton (ZMod (p^0)) := by simp only [pow_zero]; infer_instance
      exact isUnit_of_subsingleton _
    · exact (numerator_unit h).map _
  have criterion (y : ℤ_[p]) : character (p := p) (b * ((x*y : ℤ_[p]) : ℚ_[p])) = 1 ↔
      modPow p (depth b) (numerator b*x*y) = 0 := by
    change standard _ = 1 ↔ _
    rw [standard_mul,residueChar,← (ZMod.stdAddChar (N := p^depth b)).map_zero_eq_one,ZMod.injective_stdAddChar.eq_iff,mul_assoc]
  change _ ↔ modPow p (depth b) x = 0
  constructor
  · intro H
    have h := (criterion 1).mp (H 1)
    simpa [map_mul,coeff.mul_right_eq_zero] using h
  · intro H y
    apply (criterion y).mpr
    simp [map_mul,H]
end
end PadicMass

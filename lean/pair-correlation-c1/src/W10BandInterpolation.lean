module

public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace W10BandMesh
open Set MeasureTheory
open scoped ENNReal
noncomputable section

def hat (y : ℝ) (k : ℤ) : ℝ := max 0 (1 - |y - (k : ℝ)|)

theorem hat_away (y : ℝ) (a k : ℤ) (hl : (a:ℝ) ≤ y) (hu : y ≤ (a:ℝ) + 1)
    (hka : k ≠ a) (hkb : k ≠ a+1) : hat y k = 0 := by
  unfold hat
  apply max_eq_left
  rcases lt_or_gt_of_ne hka with h|h
  · have hk : k+1 ≤ a := by omega
    have hk' : (k:ℝ)+1 ≤ a := by exact_mod_cast hk
    rw [abs_of_nonneg (by linarith : 0 ≤ y - (k:ℝ))]
    linarith
  · have hk : a+2 ≤ k := by omega
    have hk' : (a:ℝ)+2 ≤ k := by exact_mod_cast hk
    rw [abs_of_nonpos (by linarith : y - (k:ℝ) ≤ 0)]
    linarith

theorem interp_knots (s : ℕ) (hs : 0 < s) (v : ℤ → ℝ)
    (hv : ∀ k : ℤ, k.natAbs ≤ s → v k = |(k : ℝ)| / s)
    (x : ℝ) (hx : x ∈ Ioo (-1:ℝ) 1) :
    (∑' k : ℤ, ENNReal.ofReal (v k * hat ((s:ℝ)*x) k)) = ENNReal.ofReal |x| := by
  let y := (s:ℝ)*x
  let a : ℤ := ⌊y⌋
  have hs' : (0:ℝ) < s := by exact_mod_cast hs
  have hl : (a : ℝ) ≤ y := Int.floor_le y
  have hu : y < (a : ℝ)+1 := Int.lt_floor_add_one y
  have hyr : -(s:ℝ) < y ∧ y < (s:ℝ) := by
    dsimp [y]; constructor <;> nlinarith [mul_lt_mul_of_pos_left hx.1 hs', mul_lt_mul_of_pos_left hx.2 hs']
  have ha : -(s:ℤ) ≤ a := by
    by_contra! hh
    have hj : a+1 ≤ -(s:ℤ) := by omega
    have hR : (a:ℝ)+1 ≤ -(s:ℝ) := by exact_mod_cast hj
    linarith [hyr.1]
  have hb : a+1 ≤ (s:ℤ) := by
    by_contra! hh
    have hj : (s:ℤ) ≤ a := by omega
    have hR : (s:ℝ) ≤ a := by exact_mod_cast hj
    linarith [hyr.2]
  have haN : a.natAbs ≤ s := by omega
  have hbN : (a+1).natAbs ≤ s := by omega
  have t0 : hat y a = 1-(y-(a:ℝ)) := by
    unfold hat
    rw [abs_of_nonneg (by linarith)]
    exact max_eq_right (by linarith)
  have t1 : hat y (a+1) = y-(a:ℝ) := by
    unfold hat
    push_cast
    rw [abs_of_nonpos (by linarith)]
    rw [max_eq_right (by linarith)]
    ring
  let T : Finset ℤ := {a,a+1}
  have hh : (∑' k : ℤ, ENNReal.ofReal (v k * hat y k)) = ∑ k ∈ T, ENNReal.ofReal (v k * hat y k) := by
    apply tsum_eq_sum
    intro k hk
    have h1 : k ≠ a := by intro he; simp [T,he] at hk
    have h2 : k ≠ a+1 := by intro he; simp [T,he] at hk
    simp [hat_away y a k hl hu.le h1 h2]
  change (∑' k : ℤ, ENNReal.ofReal (v k * hat y k)) = _
  rw [hh]
  have hne : a ≠ a+1 := by omega
  simp only [T,Finset.sum_pair hne,t0,t1,hv a haN,hv (a+1) hbN,Int.cast_add,Int.cast_one]
  rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) (by linarith)) (mul_nonneg (by positivity) (by linarith))]
  apply congrArg ENNReal.ofReal
  by_cases hzero : 0 ≤ a
  · have ha' : 0 ≤ (a:ℝ) := by exact_mod_cast hzero
    have hx' : 0 ≤ x := by by_contra! h; have := mul_neg_of_pos_of_neg hs' h; dsimp [y] at hl; linarith
    rw [abs_of_nonneg ha',abs_of_nonneg (by linarith : 0 ≤ (a:ℝ)+1),abs_of_nonneg hx']
    dsimp [y]; field_simp; ring
  · have hneg : a+1 ≤ 0 := by omega
    have hb' : (a:ℝ)+1 ≤ 0 := by exact_mod_cast hneg
    have hx' : x ≤ 0 := by by_contra! h; have := mul_pos hs' h; dsimp [y] at hu; linarith
    rw [abs_of_nonpos (by linarith : (a:ℝ) ≤ 0),abs_of_nonpos hb',abs_of_nonpos hx']
    dsimp [y]; field_simp; ring

end
end W10BandMesh

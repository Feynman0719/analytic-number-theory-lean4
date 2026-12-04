module

public import W10DualFixedPoint
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.GCongr

@[expose] public section

open W10DualFixedPoint
namespace W10GridSound
noncomputable section

def phase (n j : ℕ) : ℝ := 2*Real.pi*(j:ℝ)/(n:ℝ)

theorem cos_reduce (n j : ℕ) (hn : 0 < n) :
    Real.cos (phase n j) = Real.cos (phase n (foldIndex n (j%n))) := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hd : ((j%n:ℕ):ℝ)+(n:ℝ)*((j/n:ℕ):ℝ)=(j:ℝ) := by exact_mod_cast Nat.mod_add_div j n
  have hx : phase n j = phase n (j%n) + ((j/n:ℕ):ℝ) * (2*Real.pi) := by
    unfold phase
    rw [← hd]
    field_simp
  rw [hx,Real.cos_add_nat_mul_two_pi]
  by_cases hh : j%n ≤ n - j%n
  · simp [foldIndex, min_eq_left hh]
  · have h : j%n ≤ n := (Nat.mod_lt j hn).le
    simp only [foldIndex,min_eq_right (le_of_not_ge hh)]
    have hx' : phase n (n-j%n) = -(phase n (j%n)) + 2*Real.pi := by
      unfold phase
      rw [Nat.cast_sub h]
      field_simp
      ring
    rw [hx',Real.cos_add_two_pi,Real.cos_neg]

def realDot (n r : ℕ) (w : Array ℕ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (w[foldIndex n k]! : ℝ) * Real.cos (phase n (r*k))

theorem lower_dot (n r : ℕ) (hn : 0<n) (w : Array ℕ) (c : Array ℤ)
    (hc : ∀ j, 2*j ≤ n → (c[j]! : ℝ) - (err:ℝ) ≤ (scale:ℝ)*Real.cos (phase n j))
    (m : ℕ) : (dotLower n r w c m : ℝ) ≤ (scale:ℝ)*realDot n r w m := by
  induction m with
  | zero => simp [dotLower,realDot]
  | succ m ih =>
    have hhalf : 2 * foldIndex n ((r*m)%n) ≤ n := by
      have := Nat.mod_lt (r*m) hn
      unfold foldIndex
      omega
    have h := hc _ hhalf
    rw [← cos_reduce n (r*m) hn] at h
    have hw : (0:ℝ) ≤ (w[foldIndex n m]! : ℝ) := by positivity
    have hx := mul_le_mul_of_nonneg_left h hw
    simp only [dotLower, Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_sub,
      realDot, Finset.sum_range_succ] at ih ⊢
    linarith only [ih,hx,show
      (w[foldIndex n m]!:ℝ)*((scale:ℝ)*Real.cos (phase n (r*m))) =
      (scale:ℝ)*((w[foldIndex n m]!:ℝ)*Real.cos (phase n (r*m))) by ring,
      show (scale:ℝ)*((∑ k ∈ Finset.range m, (w[foldIndex n k]! : ℝ) * Real.cos (phase n (r*k))) +
      (w[foldIndex n m]!:ℝ)*Real.cos (phase n (r*m))) =
      (scale:ℝ)*(∑ k ∈ Finset.range m, (w[foldIndex n k]! : ℝ) * Real.cos (phase n (r*k))) +
      (scale:ℝ)*((w[foldIndex n m]!:ℝ)*Real.cos (phase n (r*m))) by ring]

end
end W10GridSound

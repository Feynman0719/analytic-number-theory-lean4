module

public import W10DualModes

@[expose] public section

noncomputable section
namespace W10DualCells

open scoped BigOperators
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-- Reflect the two closed half-grid endpoints just once on the full period. -/
def numerator {N : ℕ} (half : List ℕ) (j : Fin N) : ℕ :=
  half.getD (min j.val (N-j.val)) 0

def weight {N : ℕ} (half : List ℕ) (den : ℕ) (j : Fin N) : ℝ :=
  (numerator half j : ℝ) / den

def weightedPeriod (N : ℕ) (half : List ℕ) : ℕ :=
  ∑ i : Fin N, numerator half i

theorem reflected20 :
    weightedPeriod 400 W8Dual.atoms20 = W8Dual.fullWeight W8Dual.atoms20 ∧
    weightedPeriod 400 W8Dual.knots20 = W8Dual.fullWeight W8Dual.knots20 := by decide

theorem reflected24 :
    weightedPeriod 384 W8Dual.atoms24 = W8Dual.fullWeight W8Dual.atoms24 ∧
    weightedPeriod 384 W8Dual.knots24 = W8Dual.fullWeight W8Dual.knots24 := by decide

theorem zero_mode {p s N den : ℕ} (a v : List ℕ)
    (hp : 0 < p) (hs : 0 < s) (hden : 0 < den)
    (ha : weightedPeriod N a = W8Dual.fullWeight a)
    (hv : weightedPeriod N v = W8Dual.fullWeight v) :
    W10DualModes.unscaled (weight (N:=N) a den) (weight (N:=N) v den)
        (1/(s:ℝ)) 0 / p =
      (W8Dual.massNumerator a v s:ℝ) / ((p:ℝ)*s*den) := by
  have sw (b : List ℕ) :
      (∑ j : Fin N, weight b den j) = (weightedPeriod N b:ℝ)/(den:ℝ) := by
    simp [weight, weightedPeriod, div_eq_mul_inv, Finset.sum_mul]
  rw [W10DualModes.unscaled_zero, sw, sw, ha, hv, W8Dual.massNumerator]
  push_cast
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd' : (den : ℝ) ≠ 0 := by exact_mod_cast hden.ne'
  field_simp


end W10DualCells

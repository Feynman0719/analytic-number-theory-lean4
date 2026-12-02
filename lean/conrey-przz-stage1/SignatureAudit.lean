import Stage1
import LevinsonFinal
import Mathlib.Analysis.Fourier.PoissonSummation

open Complex MeasureTheory Levinson.Young
open scoped FourierTransform SchwartzMap
noncomputable section

-- ShiftedFiber.lean. A signed offset on an arbitrary finite box.
example : (∀ (h k : ℕ) (S : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℂ),
  let δ := fun p : ℕ × ℕ ↦ (h : ℤ) * p.1 - (k : ℤ) * p.2
  (∑ p ∈ S, F p) =
    ∑ r ∈ S.image δ, ∑ p ∈ S.filter (fun p ↦ δ p = r), F p) := @Conrey.sum_signed_fibers

-- ReducedCongruence.lean. h and k below are the coprime reduced parameters.
example : (∀ (h k : ℕ), 0 < k → Nat.Coprime h k →
  ∀ (m Δ : ℤ), (∃ n : ℤ, (h : ℤ) * m - (k : ℤ) * n = Δ) ↔
    (h : ZMod k) * (m : ZMod k) = (Δ : ZMod k)) := @Conrey.reduced_congruence

-- ProgressionPoisson.lean. Additive character with the positive translation sign.
example : (∀ (F : 𝓢(ℝ, ℂ)) (q : ℕ), 0 < q → ∀ a : ℤ,
  (∑' j : ℤ, F ((a : ℝ) + (q : ℝ) * j)) =
    (q : ℂ)⁻¹ * ∑' l : ℤ,
      Complex.exp (2 * (Real.pi : ℂ) * I * l * a / q) * (𝓕 F) ((l : ℝ) / q)) := @Conrey.progression_poisson

-- AfeShiftBlocks.lean. Both branches separately, before any absolute value estimate.
example : (∀ (dual : Bool) (T W : ℝ) (a b : ℂ) (w : ℝ → ℂ) (j h k : ℕ),
  32 ≤ T → Window T W j w → 0 ≤ W → BaseShifts a b (1-a-b) →
  0 < ‖a+b-1‖ → 0 < h → 0 < k →
  HasSum (fun r : ℤ ↦ ∑' p : ℕ × ℕ,
    if (h : ℤ) * (p.1+1 : ℕ) - (k : ℤ) * (p.2+1 : ℕ) = r
    then branchPair dual a b h k w p else 0)
    (∫ t : ℝ, branchWave dual a b h k w t)) := @Conrey.branch_shift_hasSum

#check Conrey.branch_shift_hasSum false
#check Conrey.branch_shift_hasSum true

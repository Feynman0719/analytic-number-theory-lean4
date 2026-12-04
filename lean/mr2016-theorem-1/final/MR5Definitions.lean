import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Basic

set_option autoImplicit false

namespace MR2016

/-- Closed real interval, summed over its natural-number elements. -/
noncomputable def intervalSum (f : ℕ → ℝ) (a b : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, f n

noncomputable def exceptions (f : ℕ → ℝ) (X h δ : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter fun x =>
    δ + 20000 * Real.log (Real.log h) / Real.log h <
      |intervalSum f x (x + h) / h - intervalSum f X (2 * X) / X|

end MR2016

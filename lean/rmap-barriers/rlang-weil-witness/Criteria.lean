import Mathlib.Analysis.Meromorphic.Order
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

noncomputable section
open MeasureTheory Complex
open scoped ComplexConjugate ContDiff

namespace RLang

/-- Nonnegativity of Li coefficients indexed by the positive integers. -/
def LiPositive (coeff : ℕ → ℝ) := ∀ n > 0, 0 ≤ coeff n

/-- Approximation in a specified normed space, e.g. the Nyman–Beurling span in L². -/
def ClosureCriterion {X : Type*} [NormedAddCommGroup X] (span : Set X) (target : X) :=
  target ∈ closure span

/-- Centered Mellin transform in the additive logarithmic coordinate. -/
def G (g : ℝ → ℝ) (s : ℂ) : ℂ := ∫ u : ℝ, (g u : ℂ) * exp ((s - 1/2) * u)

def Admissible (g : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ g ∧ HasCompactSupport g ∧ G g 0 = 0 ∧ G g 1 = 0

def pairedWeight (g : ℝ → ℝ) (s : ℂ) : ℝ :=
  (G g s * conj (G g (1 - conj s))).re

/-- Spectral Weil form for a finite meromorphic divisor, with poles counted negatively. -/
def Q (F : ℂ → ℂ) (g : ℝ → ℝ) : ℝ :=
  ∑ᶠ s : ℂ, ((meromorphicOrderAt F s).untop₀ : ℝ) * pairedWeight g s

def WeilPositive (F : ℂ → ℂ) : Prop := ∀ g, Admissible g → 0 ≤ Q F g

end RLang

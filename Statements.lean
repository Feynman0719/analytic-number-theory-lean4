import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Order.LiminfLimsup

/-!
# Flagship Theorem Statements (Mathlib-only Reference)

This file collects the exact definitions and statements of the four flagship
unconditional theorems proved in this repository, importing **only Mathlib** so
reviewers can audit what is proved in under a minute without building any proof
modules. Each `Prop` below is verbatim-equivalent to the proved theorem in the
linked file (verified with `-DwarningAsError=true`, zero `sorry`, and only
`[propext, Classical.choice, Quot.sound]`).
-/

noncomputable section
open Real Complex MeasureTheory Set Filter
open scoped BigOperators

namespace FlagshipStatements

/-! ## 1. Matomäki–Radziwiłł (2016, *Annals*) Theorem 1
Proved in `lean/mr2016-theorem-1/final/MR2016TheoremOne.lean` (`MR2016.theorem_1`).
-/

def mr2016IntervalSum (f : ℕ → ℝ) (a b : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc ⌈a⌉₊ ⌊b⌋₊, f n

def mr2016Exceptions (f : ℕ → ℝ) (X h δ : ℝ) : Finset ℕ := by
  classical
  exact (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter fun x =>
    δ + 20000 * Real.log (Real.log h) / Real.log h <
      |mr2016IntervalSum f x (x + h) / h - mr2016IntervalSum f X (2 * X) / X|

def MR2016Theorem1 : Prop :=
  ∃ C : ℝ, 1 < C ∧ ∀ f : ℕ → ℝ,
    f 1 = 1 →
    (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n) →
    (∀ n : ℕ, 0 < n → |f n| ≤ 1) →
    ∀ X h δ : ℝ, 2 ≤ h → h ≤ X → 0 < δ →
      ((mr2016Exceptions f X h δ).card : ℝ) ≤ C * X *
        ((Real.log h) ^ (1 / 3 : ℝ) / (δ ^ 2 * h ^ (δ / 25)) +
          1 / (δ ^ 2 * (Real.log X) ^ (1 / 50 : ℝ)))

/-! ## 2. Newman's Conjecture Λ ≥ 0 (Rodgers–Tao 2020 / Dobner 2020)
Proved in `lean/newman-conjecture/NewmanMain.lean`
(`Newman.infinitely_many_nonreal_zeros`, `Newman.realZeroTimes_nonnegative`).
-/

def newmanMode (n : ℕ) (u : ℝ) : ℝ :=
  (2 * π ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u) - 3 * π * (n : ℝ) ^ 2 * Real.exp (5 * u)) *
    Real.exp (-π * (n : ℝ) ^ 2 * Real.exp (4 * u))

def newmanPhi (u : ℝ) : ℝ := ∑' n : ℕ, newmanMode n u

def newmanH (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((Real.exp (t * u ^ 2) * newmanPhi u : ℝ) : ℂ) * Complex.cos (z * u)

def newmanRealZeroTimes : Set ℝ :=
  {t | ∀ z : ℂ, newmanH t z = 0 → z.im = 0}

def NewmanInfinitelyManyNonrealZeros : Prop :=
  ∀ ε R : ℝ, 0 < ε → 0 < R → ∃ z : ℂ, ‖z‖ > R ∧ z.im ≠ 0 ∧ newmanH (-ε) z = 0

def NewmanRealZeroTimesNonnegative : Prop :=
  ∀ t : ℝ, t ∈ newmanRealZeroTimes → 0 ≤ t

/-! ## 3. Levinson's κ > 1/3 Theorem (Young 2010)
Proved in `lean/levinson-one-third/final/LevinsonFinal.lean`
(`Levinson.proportion_gt_one_third`).
-/

def stripZerosBelow (T : ℝ) : Set ℂ :=
  {z : ℂ | riemannZeta z = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ 0 < z.im ∧ z.im < T}

def levinsonN (T : ℝ) : ℕ := by
  classical
  exact if h : (stripZerosBelow T).Finite then
    ∑ z ∈ h.toFinset, analyticOrderNatAt riemannZeta z
  else 0

def levinsonN₀ (T : ℝ) : ℕ := by
  classical
  exact if h : (stripZerosBelow T).Finite then
    ∑ z ∈ h.toFinset.filter (fun z => z.re = 1 / 2), analyticOrderNatAt riemannZeta z
  else 0

def LevinsonProportionGtOneThird : Prop :=
  (1 / 3 : ℝ) < Filter.liminf
    (fun T : ℝ => (levinsonN₀ T : ℝ) / (levinsonN T : ℝ)) Filter.atTop

/-! ## 4. Ingham Zero-Density Theorem
Proved in `lean/ingham-zero-density/stage6/control-stage6.9mTAxi/TargetDraft.lean`
(`control_ingham_density`).
-/

def InghamZeroDensity : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ σ T : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 2 ≤ T →
    ∀ S : Finset ℂ,
      (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧ 0 < ρ.im ∧ ρ.im ≤ T) →
      (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
        C * T ^ (3 * (1 - σ) / (2 - σ)) * (Real.log T) ^ 5

end FlagshipStatements

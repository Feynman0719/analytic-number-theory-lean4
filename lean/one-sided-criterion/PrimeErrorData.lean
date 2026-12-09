import QuadTwistPrimeExist
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.LogDeriv

open Complex Filter Set DirichletCharacter
open scoped Topology Classical
namespace OneSided
noncomputable section
variable {q : ℕ} [NeZero q]

def entireL (χ : DirichletCharacter ℂ q) : ℂ → ℂ :=
  if χ = 1 then LFunctionTrivChar₁ q else χ.LFunction

theorem entireL_diff (χ : DirichletCharacter ℂ q) : Differentiable ℂ (entireL χ) := by
  classical
  by_cases h : χ = 1
  · simpa [entireL,h] using differentiable_LFunctionTrivChar₁ q
  · simpa [entireL,h] using differentiable_LFunction h

theorem entireL_ne_one_point (χ : DirichletCharacter ℂ q) : entireL χ 1 ≠ 0 := by
  by_cases h : χ = 1
  · simpa [entireL,h] using LFunctionTrivChar₁_apply_one_ne_zero q
  · simpa [entireL,h] using χ.LFunction_ne_zero_of_one_le_re (.inl h) (s := 1) (by simp)

theorem entireL_ne_iff (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : s ≠ 1) :
    entireL χ s ≠ 0 ↔ χ.LFunction s ≠ 0 := by
  by_cases h : χ = 1
  · subst χ
    simp [entireL,LFunctionTrivChar₁,Function.update_of_ne hs,sub_ne_zero.mpr hs,LFunctionTrivChar]
  · simp [entireL,h]

def zeroOrder (χ : DirichletCharacter ℂ q) (s : ℂ) : ℕ := analyticOrderNatAt (entireL χ) s

theorem order_zero_iff (χ : DirichletCharacter ℂ q) (s : ℂ) :
    zeroOrder χ s = 0 ↔ entireL χ s ≠ 0 := by
  have H := (entireL_diff χ).differentiableOn.analyticOnNhd isOpen_univ
  have h : analyticOrderAt (entireL χ) s ≠ ⊤ := by
    intro e
    apply entireL_ne_one_point χ
    exact congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero s (fun z ↦ H z trivial)).mp e) 1
  rw [← (H s trivial).analyticOrderAt_eq_zero]
  change (analyticOrderAt (entireL χ) s).toNat = 0 ↔ _
  lift analyticOrderAt (entireL χ) s to ℕ using h with n
  simp

def residueNumerator (d : Nat.Primes) (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q, ((zeroOrder χ s:ℂ) - zeroOrder (QuadTwistFinal.quadTwist χ d.val) s)

def primeResidue (d : Nat.Primes) (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  residueNumerator d q s / ((q.totient:ℂ)*s*(1-s))

def weight (d : Nat.Primes) (q n : ℕ) : ℝ :=
  if (n : ZMod q) = 1 then ArithmeticFunction.vonMangoldt n * (1 - (jacobiSym n d.val:ℝ)) else 0

def regularSum (d : Nat.Primes) (q : ℕ) [NeZero q] (s : ℂ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ q,
    (logDeriv (entireL (QuadTwistFinal.quadTwist χ d.val)) s - logDeriv (entireL χ) s)

def primeConstant (d : Nat.Primes) (q : ℕ) [NeZero q] : ℝ :=
  ((regularSum d q 1).re - 1) / q.totient

def primeRemainder (d : Nat.Primes) (q : ℕ) [NeZero q] (x : ℝ) : ℝ :=
  (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, weight d q n * ((n:ℝ)⁻¹ - x⁻¹)) -
    Real.log x / q.totient - primeConstant d q
end
end OneSided

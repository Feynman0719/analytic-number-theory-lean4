import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic

namespace KroneckerClass

/-- Roots of the integral generator's equation modulo a rational prime. -/
def generatorRoots (p : ℕ) [Fact p.Prime] (a b : ℤ) :=
  {x : ZMod p // x^2 = b*x+a}

theorem odd_generator_roots (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a b : ℤ) :
    (Nat.card (generatorRoots p a b) : ℤ) = legendreSym p (QuadraticAlgebra.discr a b) + 1 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    exact hp ((Nat.prime_dvd_prime_iff_eq Fact.out Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h))
  let D := QuadraticAlgebra.discr a b
  let R := ↥({y : ZMod p | y^2 = (D : ZMod p)} : Set (ZMod p))
  let e : generatorRoots p a b ≃ R :=
    { toFun := fun x ↦ ⟨2*x.val-b, by
        change _ = ((b^2+4*a:ℤ):ZMod p); push_cast
        linear_combination 4*x.property⟩
      invFun := fun y ↦ ⟨(y.val+b)/2, by
        have hy := y.property
        change _ = ((b^2+4*a:ℤ):ZMod p) at hy
        push_cast at hy
        field_simp; linear_combination hy⟩
      left_inv := fun x ↦ Subtype.ext (by field_simp; ring)
      right_inv := fun y ↦ Subtype.ext (by field_simp; ring) }
  rw [Nat.card_congr e]
  simpa only [R, Nat.card_eq_fintype_card, Set.toFinset_card] using legendreSym.card_sqrts p hp D
theorem two_generator_roots (a b : ℤ) :
    (Nat.card (generatorRoots 2 a b) : ℤ) =
      ZMod.χ₈ ((QuadraticAlgebra.discr a b : ℤ) : ZMod 8) + 1 := by
  let r := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)
  have h : ∀ u v : ZMod 8, (Fintype.card {x : ZMod 2 // x^2 = r v*x + r u} : ℤ) =
      ZMod.χ₈ (v^2+4*u) + 1 := by decide
  simpa [generatorRoots, Nat.card_eq_fintype_card, r, QuadraticAlgebra.discr] using
    h (a : ZMod 8) (b : ZMod 8)
end KroneckerClass

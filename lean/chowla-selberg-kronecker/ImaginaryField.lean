import FundamentalPrime
import PrimeToGlobal
import DiscriminantChar
import Mathlib.RingTheory.QuadraticAlgebra

open NumberField Module QuadraticAlgebra
namespace KroneckerClass
/-- A fundamental discriminant together with its imaginary sign. -/
structure ImaginaryDiscriminant where
  val : ℤ
  negative : val < 0
  fundamental : val.IsFundamentalDiscr

namespace ImaginaryDiscriminant
variable (d : ImaginaryDiscriminant)

abbrev coeffA := d.val / 4
abbrev coeffB := d.val % 4
abbrev FieldOf := QuadraticAlgebra ℚ (d.coeffA:ℚ) (d.coeffB:ℚ)

theorem equation_discr : discr d.coeffA d.coeffB = d.val :=
  discr_ediv_emod d.fundamental.emod_four_eq_zero_or_one

instance nonsquare : Fact (¬ IsSquare (discr (d.coeffA:ℚ) (d.coeffB:ℚ))) where
  out := by
    rw [discr_intCast,d.equation_discr]
    rintro ⟨x,hx⟩
    have h : (d.val:ℚ) < 0 := by exact_mod_cast d.negative
    nlinarith [sq_nonneg x]

noncomputable instance fieldInst : Field d.FieldOf :=
  inferInstanceAs (Field (QuadraticAlgebra ℚ (d.coeffA:ℚ) (d.coeffB:ℚ)))

instance numberField : NumberField d.FieldOf where
  to_charZero := inferInstanceAs (CharZero (QuadraticAlgebra ℚ _ _))
  to_finiteDimensional := by
    exact Module.Finite.of_basis (basis (d.coeffA:ℚ) (d.coeffB:ℚ))

theorem degree : finrank ℚ d.FieldOf = 2 := finrank_eq_two ..

instance totallyComplex : IsTotallyComplex d.FieldOf where
  isComplex v := InfinitePlace.not_isReal_iff_isComplex.mp (by
    intro hv
    let f := InfinitePlace.embedding_of_isReal hv
    let t := f (omega : d.FieldOf)
    have H := congrArg f (omega_mul_omega_eq_algebraMap (R := ℚ) (a := (d.coeffA:ℚ)) (b := (d.coeffB:ℚ)))
    have H' : t*t = (d.coeffA:ℝ)+(d.coeffB:ℝ)*t := by simpa [t] using H
    have HD : (d.coeffB:ℝ)^2 + 4*(d.coeffA:ℝ) = (d.val:ℝ) := by exact_mod_cast d.equation_discr
    have hn : (d.val:ℝ) < 0 := by exact_mod_cast d.negative
    nlinarith [sq_nonneg (2*t-(d.coeffB:ℝ))])

theorem field_discr : NumberField.discr d.FieldOf = d.val := by
  let e : QuadraticAlgebra ℤ d.coeffA d.coeffB ≃ₐ[ℤ] 𝓞 d.FieldOf :=
    QuadraticAlgebra.Int.algEquivIntegralClosure (d.equation_discr.symm ▸ d.fundamental)
  let b := basis d.coeffA d.coeffB
  rw [← NumberField.discr_eq_discr d.FieldOf (b.map e.toLinearEquiv)]
  change Algebra.discr ℤ (e ∘ b) = _
  rw [← Algebra.discr_eq_discr_of_algEquiv, Algebra.discr_quadraticAlgebra]
  exact d.equation_discr

theorem prime_count (p : ℕ) [Fact p.Prime] :
    (Nat.card (NormFiber d.FieldOf p) : ℤ) = primeSymbol d.val p + 1 := by
  have h := fundamental_prime_index d.fundamental p
  have eq : {I : Ideal (𝓞 d.FieldOf) // Ideal.absNorm I = p} ≃
      {I : Ideal (𝓞 d.FieldOf) // Nat.card (𝓞 d.FieldOf ⧸ I) = p} :=
    Equiv.subtypeEquivRight fun I ↦ by rw [Ideal.absNorm_eq_natCard]
  rw [Nat.card_congr eq]
  exact h

end ImaginaryDiscriminant
end KroneckerClass

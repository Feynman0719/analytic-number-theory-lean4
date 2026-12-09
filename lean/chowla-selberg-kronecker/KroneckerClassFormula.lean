import ImaginaryField

open NumberField Module Real
open scoped UpperHalfPlane LSeries.notation
namespace KroneckerClass.ImaginaryDiscriminant
noncomputable section
variable (d : ImaginaryDiscriminant)

instance levelNeZero : NeZero d.val.natAbs := ⟨Int.natAbs_ne_zero.mpr d.negative.ne⟩

def sqrtFieldEquiv : d.FieldOf ≃ₐ[ℚ] QuadraticAlgebra ℚ (d.val:ℚ) 0 := by
  have e := QuadraticAlgebra.algEquivDiscrZero (d.coeffA:ℚ) (d.coeffB:ℚ)
  rwa [QuadraticAlgebra.discr_intCast,d.equation_discr] at e

def character : DirichletCharacter ℂ d.val.natAbs :=
  (exists_discriminant_char d.val d.negative d.fundamental).choose

theorem character_prime (p : ℕ) [Fact p.Prime] : d.character p = (primeSymbol d.val p : ℂ) :=
  (exists_discriminant_char d.val d.negative d.fundamental).choose_spec.2 p

theorem character_nonprincipal : d.character ≠ 1 := by
  intro hc
  have h : d.character (-1) = -1 := (exists_discriminant_char d.val d.negative d.fundamental).choose_spec.1
  rw [hc,MulChar.one_apply (by simp)] at h
  norm_num at h

theorem ideal_counts (n : ℕ) (hn : n ≠ 0) : (Nat.card (NormFiber d.FieldOf n) : ℂ) =
    (1 ⍟ (fun k : ℕ ↦ d.character (k : ZMod d.val.natAbs))) n := by
  apply ideal_counts_of_prime_values d.degree d.character _ n hn
  intro p hp
  let : Fact p.Prime := ⟨hp⟩
  rw [d.character_prime]
  refine ⟨by exact_mod_cast d.prime_count p,?_⟩
  rcases primeSymbol_trichotomy d.val p with h|h|h <;> simp [h]

theorem dedekind_factorization {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta d.FieldOf s = riemannZeta s * d.character.LFunction s :=
  factorization_of_ideal_counts d.FieldOf d.character d.ideal_counts hs

abbrev classes := ClassGroup (𝓞 d.FieldOf)
abbrev classNumber := Fintype.card d.classes
abbrev unitCount := Nat.card (𝓞 d.FieldOf)ˣ
def scale := Real.sqrt |(d.val : ℝ)| / 2

theorem kronecker_class_limit :
    ∃ τ : d.classes → ℍ,
      (∀ c (s : ℝ), 1 < s → HasSum (fun I : ClassIdeals c ↦ (Ideal.absNorm I.val.val:ℝ)^(-s))
        (KroneckerLimit.epsteinZeta (τ c) s / ((d.unitCount:ℝ) * d.scale^s))) ∧
      (∀ s : ℝ, 1 < s → dedekindZeta d.FieldOf s =
        (((∑ c, KroneckerLimit.epsteinZeta (τ c) s) / ((d.unitCount:ℝ)*d.scale^s) : ℝ):ℂ)) ∧
      d.character.LFunction 1 = (d.classNumber:ℂ)*π / ((d.unitCount:ℂ)*(d.scale:ℂ)) ∧
      ((∑ c, etaHeight (τ c) : ℝ):ℂ) = (d.classNumber:ℂ)/2 *
        ((eulerMascheroniConstant:ℂ) - (Real.log (2 * Real.sqrt |(d.val:ℝ)|):ℂ) -
          deriv d.character.LFunction 1 / d.character.LFunction 1) := by
  classical
  let σ : d.FieldOf →+* ℂ := Classical.choice inferInstance
  obtain ⟨τ,hf,he⟩ := class_epstein_decomposition_with_fibers d.degree σ
  have hA : areaScale d.FieldOf = d.scale := by rw [areaScale,scale,d.field_discr]
  rw [hA] at hf he
  refine ⟨τ,hf,he,?_⟩
  let : Finite (𝓞 d.FieldOf)ˣ := finite_units d.degree
  have hw : (0:ℝ) < d.unitCount := Nat.cast_pos.mpr Nat.card_pos
  have hp : 0 < d.scale := hA ▸ areaScale_pos
  have H := compare_class_sum τ d.character d.character_nonprincipal d.scale d.unitCount hp hw (by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have h := he s hs
    rw [d.dedekind_factorization (by exact hs),Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_cpow hp.le] at h
    have hden : ((d.unitCount:ℝ):ℂ) * (d.scale:ℂ)^(s:ℂ) ≠ 0 := by
      rw [← Complex.ofReal_cpow hp.le, ← Complex.ofReal_mul]
      exact_mod_cast (mul_pos hw (Real.rpow_pos_of_pos hp s)).ne'
    linear_combination (norm := ring) (-(eq_div_iff hden).mp h))
  refine ⟨by simpa using H.1,?_⟩
  have hd := Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr d.negative.ne : (d.val:ℝ) ≠ 0))
  have hl : Real.log (2 * Real.sqrt |(d.val:ℝ)|) = 2*Real.log 2 + Real.log d.scale := by
    rw [scale,Real.log_div hd.ne' (by norm_num), Real.log_mul (by norm_num) hd.ne']; ring
  rw [H.2,hl]; push_cast; unfold classNumber classes; ring
end
end KroneckerClass.ImaginaryDiscriminant

#print axioms KroneckerClass.class_sum_finite_part
#print axioms KroneckerClass.compare_class_sum
#print axioms KroneckerClass.exists_ideal_point_equiv
#print axioms KroneckerClass.norm_principal
#print axioms KroneckerClass.ideal_area
#print axioms KroneckerClass.partial_zeta
#print axioms KroneckerClass.class_epstein_decomposition_with_fibers
#print axioms KroneckerClass.ideal_count_mul
#print axioms KroneckerClass.prime_norm_divisor_or_scalar
#print axioms KroneckerClass.inert_step
#print axioms KroneckerClass.ramified_step
#print axioms KroneckerClass.split_step
#print axioms KroneckerClass.ideal_counts_of_prime_values
#print axioms KroneckerClass.fundamental_prime_index
#print axioms KroneckerClass.exists_discriminant_char
#print axioms KroneckerClass.ImaginaryDiscriminant.field_discr
#print axioms KroneckerClass.ImaginaryDiscriminant.character_prime
#print axioms KroneckerClass.ImaginaryDiscriminant.character_nonprincipal
#print axioms KroneckerClass.ImaginaryDiscriminant.ideal_counts
#print axioms KroneckerClass.ImaginaryDiscriminant.dedekind_factorization
#print axioms KroneckerClass.ImaginaryDiscriminant.kronecker_class_limit

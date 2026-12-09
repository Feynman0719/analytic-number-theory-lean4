import Recurrence
import Factorization

open NumberField Module Ideal ArithmeticFunction
open scoped LSeries.notation
namespace KroneckerClass
variable {K : Type*} [Field K] [NumberField K]
private theorem norm_one_count : Nat.card (NormFiber K 1) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  exact ⟨⟨⊤,absNorm_top⟩,fun x ↦ Subtype.ext (absNorm_eq_one_iff.mp x.property)⟩

set_option backward.isDefEq.respectTransparency.types false in
theorem ideal_counts_of_prime_values (hK : finrank ℚ K = 2) {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N)
    (hpv : ∀ p : ℕ, p.Prime →
      (Nat.card (NormFiber K p) : ℂ) = χ p + 1 ∧
        (χ p = -1 ∨ χ p = 0 ∨ χ p = 1)) :
    ∀ n : ℕ, n ≠ 0 → (Nat.card (NormFiber K n) : ℂ) = (1 ⍟ (fun k : ℕ ↦ χ (k:ZMod N))) n := by
  have he : (1 ⍟ (fun k : ℕ ↦ χ (k:ZMod N))) = ⇑χ.zetaMul := by
    rw [LSeries.one_convolution_eq_zeta_convolution,LSeries.convolution,DirichletCharacter.zetaMul]
    congr 2
    ext n
    by_cases hn : n = 0 <;> simp [toArithmeticFunction,hn]
  rw [he]
  intro n
  refine Nat.recOnPrimeCoprime (motive := fun n ↦ n ≠ 0 → (Nat.card (NormFiber K n):ℂ) = χ.zetaMul n) (fun h ↦ False.elim (h rfl)) ?_ ?_ n
  · intro p k hp _
    let A (j : ℕ) := Nat.card (NormFiber K (p^j))
    let z := χ (p:ZMod N)
    let G (j : ℕ) := ∑ i ∈ Finset.range (j+1), z^i
    have hG (j : ℕ) : χ.zetaMul (p^j) = G j := by
      simp only [DirichletCharacter.zetaMul, toArithmeticFunction, coe_zeta_mul_apply, coe_mk,
        Nat.sum_divisors_prime_pow hp,pow_eq_zero_iff',hp.ne_zero,ne_eq,false_and, ↓reduceIte,
        Nat.cast_pow,map_pow,G,z]
    rw [hG]
    obtain ⟨hval,ht⟩ := hpv p hp
    have h1 : (A 1 : ℂ) = z+1 := by simpa [A,z] using hval
    have recurrence (j : ℕ) : (A (j+2):ℂ) + z * (A j:ℂ) = (z+1)*(A (j+1):ℂ) := by
      rcases ht with hh|hh|hh
      · change z = -1 at hh
        have hc : Nat.card (NormFiber K p) = 0 := by exact_mod_cast (show (Nat.card (NormFiber K p):ℂ) = 0 by simpa [z,hh] using hval)
        have H := inert_step hK hp hc (p^j)
        have eq : A (j+2) = A j := by simpa [A,pow_add,mul_comm] using H
        rw [hh,eq]; ring
      · change z = 0 at hh
        have hc : Nat.card (NormFiber K p) = 1 := by exact_mod_cast (show (Nat.card (NormFiber K p):ℂ) = 1 by simpa [A,hh] using h1)
        have H := ramified_step hK hp hc (p^(j+1))
        have eq : A (j+2) = A (j+1) := by simpa [A,pow_succ',mul_assoc] using H
        rw [hh,eq]; ring
      · change z = 1 at hh
        have hc : Nat.card (NormFiber K p) = 2 := by exact_mod_cast (show (Nat.card (NormFiber K p):ℂ) = 2 by simpa [A,hh,one_add_one_eq_two] using h1)
        have H := split_step hK hp hc (p^j)
        have eq : A (j+2)+A j = 2*A (j+1) := by simpa [A,pow_add,mul_comm] using H
        rw [hh,one_mul,one_add_one_eq_two]; exact_mod_cast eq
    have both (j : ℕ) : (A j:ℂ) = G j ∧ (A (j+1):ℂ) = G (j+1) := by
      induction j with
      | zero =>
        constructor
        · simp [A,G,norm_one_count]
        · simpa [G,Finset.sum_range_succ,add_comm] using h1
      | succ j ih =>
        refine ⟨ih.2,?_⟩
        have H := recurrence j
        rw [ih.1,ih.2] at H
        have d (i : ℕ) : G (i+1) = G i + z^(i+1) := Finset.sum_range_succ ..
        rw [d (j+1),d j,pow_succ z (j+1)]
        rw [d j] at H
        linear_combination H
    exact (both k).1
  · intro a b ha hb hab ia ib _
    rw [ideal_count_mul hab,Nat.cast_mul,ia (by omega),ib (by omega),
      χ.isMultiplicative_zetaMul.map_mul_of_coprime hab]
end KroneckerClass

import IdealZeta
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.MeasureTheory.Measure.Count

open MeasureTheory
open scoped ENNReal
namespace SiegelMass
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The split quadratic form in 2k variables, written in hyperbolic coordinates. -/
def splitGauss (ψ : AddChar F ℂ) (b : F) (k : ℕ) : ℂ :=
  ∑ w : Fin k → F × F, ψ (∑ i, (w i).1 * ((w i).2 * b))

theorem splitGauss_eq (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (b : F) (k : ℕ) :
    splitGauss ψ b k = (if b = 0 then (Fintype.card F : ℂ)^2 else Fintype.card F)^k := by
  classical
  have plane : (∑ w : F × F, ψ (w.1 * (w.2 * b))) =
      if b = 0 then (Fintype.card F : ℂ)^2 else Fintype.card F := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp_rw [AddChar.sum_mulShift _ hψ]
    by_cases hb : b = 0 <;> simp [hb, sq, mul_eq_zero]
  unfold splitGauss
  have factor (s : Finset (Fin k)) (x : Fin k → F) :
      ψ (∑ i ∈ s, x i) = ∏ i ∈ s, ψ (x i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi, ψ.map_add_eq_mul, ih]
  simp_rw [factor]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (w : F × F) ↦ ψ (w.1 * (w.2 * b)))]
  simp [plane]

private def zeroIdeal (F : Type*) [Field F] [Fintype F] : FiniteIdeal F :=
  ⟨⊥, Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := ⊥))⟩
private def unitIdeal (F : Type*) [Field F] [Fintype F] : FiniteIdeal F :=
  ⟨⊤, Finite.of_surjective _ (Ideal.Quotient.mk_surjective (I := ⊤))⟩

omit [DecidableEq F] in
theorem field_zeta_lower (μ : ℝ) :
    1 + (Fintype.card F : ℝ≥0∞)^(-μ) ≤ idealZeta F μ := by
  classical
  have h : unitIdeal F ≠ zeroIdeal F := fun e ↦ top_ne_bot (congrArg Subtype.val e)
  have ht : index F (unitIdeal F) = 1 := by
    change Nat.card (F ⧸ (⊤ : Ideal F)) = 1
    let : Subsingleton (F ⧸ (⊤ : Ideal F)) := (Ideal.Quotient.subsingleton_iff).mpr rfl
    exact Nat.card_unique
  have hz : index F (zeroIdeal F) = Fintype.card F := by
    exact (Nat.card_congr (RingEquiv.quotientBot F).toEquiv).trans Nat.card_eq_fintype_card
  have H := sum_le_tsum ({unitIdeal F, zeroIdeal F} : Finset (FiniteIdeal F))
    (f := fun I ↦ (index F I : ℝ≥0∞)^(-μ))
  simpa [h,ht,hz,idealZeta] using H

/-- Counting Haar measures on a finite field and its split quadratic space. -/
theorem lintegral_splitGauss_le_idealZeta [MeasurableSpace F] [MeasurableSingletonClass F]
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (μ : ℝ) (k : ℕ) (hk : μ + 1 ≤ k) :
    ∫⁻ b, ENNReal.ofReal ‖splitGauss ψ b k‖ ∂Measure.count ≤
      idealZeta F μ * (Fintype.card F : ℝ≥0∞)^(2*k) := by
  classical
  let q : ℝ≥0∞ := Fintype.card F
  have hq : 1 ≤ q := by change (1 : ℝ≥0∞) ≤ (Fintype.card F : ℝ≥0∞); exact_mod_cast (Fintype.card_pos (α := F) : 1 ≤ _)
  have h0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq)
  have ht : q ≠ ⊤ := ENNReal.natCast_ne_top _
  have exponent : q * q^k ≤ q^(-μ) * q^(2*k) := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ h0 ht]
    calc
      _ = q^(1 + (k : ℝ)) := by rw [ENNReal.rpow_add _ _ h0 ht, ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le hq (by push_cast; linarith)
  rw [lintegral_count,tsum_fintype]
  calc
    _ ≤ ∑ b : F, ((if b = 0 then q^(2*k) else 0) + q^k) := by
      apply Finset.sum_le_sum
      intro b _
      rw [splitGauss_eq ψ hψ]
      by_cases hb : b = 0
      · simp [hb, norm_pow, ← pow_mul, ENNReal.ofReal_pow, q]
      · simp [hb, norm_pow, ENNReal.ofReal_pow, q]
    _ = q^(2*k) + q*q^k := by simp [Finset.sum_add_distrib,nsmul_eq_mul,q]
    _ ≤ (1 + q^(-μ)) * q^(2*k) := by rw [add_mul,one_mul]; gcongr
    _ ≤ _ := by gcongr; exact field_zeta_lower μ

end
end SiegelMass

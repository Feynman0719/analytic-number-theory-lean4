import IdealZeta
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Analysis.SpecificLimits.Basic

/-! Finite-index ideals of the p-adic integers and their ideal zeta function. -/

open SiegelMass
open scoped ENNReal
namespace PadicMass
noncomputable section
variable (p : ℕ) [Fact p.Prime]
abbrev modPow (k : ℕ) := PadicInt.toZModPow (p := p) k
theorem onto (k : ℕ) : Function.Surjective (modPow p k) := fun a ↦
  ⟨(a.val : ℤ_[p]),by simp [modPow]⟩
def quot (k : ℕ) := RingHom.quotientKerEquivOfSurjective (onto p k)
def layerIdeal (k : ℕ) : FiniteIdeal ℤ_[p] :=
  ⟨RingHom.ker (modPow p k),Finite.of_equiv _ (quot p k).toEquiv.symm⟩
theorem index_layer (k : ℕ) : index ℤ_[p] (layerIdeal p k) = p^k := by
  change Nat.card (ℤ_[p] ⧸ RingHom.ker (modPow p k)) = _
  simpa [Nat.card_eq_fintype_card] using Nat.card_congr (quot p k).toEquiv
def ideals : ℕ ≃ FiniteIdeal ℤ_[p] := Equiv.ofBijective (layerIdeal p) (by
  constructor
  · intro a b h
    have e := congrArg (index ℤ_[p]) h
    simp only [index_layer] at e
    exact Nat.pow_right_injective (Fact.out : p.Prime).one_lt e
  · intro I
    have h : I.val ≠ ⊥ := by
      intro e
      have ff := I.property
      rw [e] at ff
      have := Finite.of_equiv _ (RingEquiv.quotientBot ℤ_[p]).toEquiv
      let : Infinite ℤ_[p] := Infinite.of_injective (Nat.cast : ℕ → ℤ_[p]) Nat.cast_injective
      exact not_finite ℤ_[p]
    obtain ⟨k,hk⟩ := PadicInt.ideal_eq_span_pow_p h
    exact ⟨k,Subtype.ext ((PadicInt.ker_toZModPow k).trans hk.symm)⟩)
theorem idealZeta_eq (μ : ℝ) : idealZeta ℤ_[p] μ = (1 - (p : ℝ≥0∞)^(-μ))⁻¹ := by
  unfold idealZeta
  rw [← (ideals p).tsum_eq (fun I ↦ (index ℤ_[p] I : ℝ≥0∞)^(-μ))]
  change (∑' k : ℕ, (index ℤ_[p] (layerIdeal p k) : ℝ≥0∞)^(-μ)) = _
  simp_rw [index_layer,Nat.cast_pow,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,
    mul_comm (_ : ℝ) (-μ),ENNReal.rpow_mul,ENNReal.rpow_natCast]
  exact ENNReal.tsum_geometric _
theorem idealZeta_ne_top {μ : ℝ} (hμ : 0 < μ) : idealZeta ℤ_[p] μ ≠ ⊤ := by
  rw [idealZeta_eq,ENNReal.inv_ne_top]
  apply ne_of_gt
  apply tsub_pos_of_lt
  exact ENNReal.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (Fact.out : p.Prime).one_lt)
    (by linarith)
end
end PadicMass

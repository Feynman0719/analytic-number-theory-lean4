import FewTranslatesBypass

/-!
# Two-Stage Greedy Covering from `FewTranslatesBypass.isSpread_tight_of_second_moment`

Building directly on `FewTranslatesBypass`, this module proves a general two-stage greedy covering
theorem that improves the leading constant of `New.IsSpread.exists_few_le_finrank_iSup_range`
from `5/2` (and `2` for the sharp old recurrence) down to `3/2`, and down to `1` in `log(b^2)` in
the Poincaré `ε = 9 / b^4`, `δ = 2 / b^2` regime.

## Main results
1. `FewTranslatesBypass.IsTightSpread`: the tightened spreading predicate
   `dim (comap (B s) F) ≤ (ε + min (√(α(1+ε))) (α + √(3αε))) · dim V`.
2. `FewTranslatesBypass.IsTightSpread.exists_few_two_stage_master`:
   For any `0 < ε < 1/16` and target missing share `δ` with `3 ε < δ ≤ 1`,
   `#t · dim V ≤ log (4 c₁ / (δ - 3 ε)²) · dim W + 2 · dim V` translates span at least
   `(1 - δ) · dim W`, where `c₁ = ε + √(3 ε)`.
3. `FewTranslatesBypass.IsTightSpread.exists_few_le_finrank_iSup_range_tight`:
   At `δ = 16 ε`, `#t · dim V ≤ (3/2) · log (ε⁻¹) · dim W + 2 · dim V` (leading constant `3/2`
   vs. public `5/2`).
4. `FewTranslatesBypass.IsTightSpread.exists_few_b4_regime`:
   At `ε = 9 / b^4`, `δ = 2 / b^2` (`b ≥ 10`),
   `#t · dim V ≤ (log (b^2) + log 9) · dim W + 2 · dim V` (leading constant `1` in `log (b^2)`).
5. `FewTranslatesBypass.isSpread_of_second_moment_compat`:
   Explicit-argument-order compatible wrapper (`S, T, ..., Γ`) matching `New.isSpread_of_second_moment`.
-/

open Module LinearMap Finset Submodule Real
open scoped InnerProductSpace BigOperators

namespace FewTranslatesBypass

section CompatAndWitness

/-- Wrapper matching the exact argument order `(S, T, ..., Γ)` of `New.isSpread_of_second_moment`. -/
theorem isSpread_of_second_moment_compat
    {S T : Type}
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {Γ : Type} [Group Γ] {ρ : Representation ℂ Γ T} [Fintype Γ]
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {pr₀ : T →ₗ[ℂ] T}
    (hpr₀ : pr₀.IsSymmetricProjection) (h_comm : ∀ s : Γ, Commute pr₀ (ρ s)) {B : S →ₗ[ℂ] T}
    {ε : ℝ} (hε : 0 ≤ ε) (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε)
    (h_moment : finrank ℂ (range pr₀) * ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) :
    IsSpread (fun s : Γ ↦ pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) (3 / 2 * ε) :=
  isSpread_of_second_moment hρ hpr₀ h_comm hε h_isom h_moment

end CompatAndWitness

section TwoStageCovering

variable {Θ V W : Type} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
  [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]

/-- Tightened spreading property supplied by `isSpread_tight_of_second_moment`. -/
def IsTightSpread (B : Θ → V →ₗ[ℂ] W) (ε : ℝ) : Prop :=
  ∀ F : Submodule ℂ W,
    let α : ℝ := finrank ℂ F / finrank ℂ W
    ∃ s : Θ, (finrank ℂ (F.comap (B s)) : ℝ) ≤
      (ε + min (Real.sqrt (α * (1 + ε))) (α + Real.sqrt (3 * α * ε))) * finrank ℂ V

/-- `isSpread_tight_of_second_moment` directly produces `IsTightSpread`. -/
theorem isTightSpread_of_second_moment
    {Γ S T : Type} [Group Γ] [Fintype Γ]
    [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
    [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
    {ρ : Representation ℂ Γ T}
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {pr₀ : T →ₗ[ℂ] T}
    (hpr₀ : pr₀.IsSymmetricProjection) (h_comm : ∀ s : Γ, Commute pr₀ (ρ s)) {B : S →ₗ[ℂ] T}
    {ε : ℝ} (hε : 0 ≤ ε) (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε)
    (h_moment : finrank ℂ (range pr₀) * ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) :
    IsTightSpread (fun s : Γ ↦ pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) ε :=
  isSpread_tight_of_second_moment hρ hpr₀ h_comm hε h_isom h_moment

/-- Rank-nullity identity: adding `range A` to `F` increases dimension by `dim V - dim (A⁻¹ F)`. -/
lemma finrank_sup_range_add_finrank_comap (A : V →ₗ[ℂ] W) (F : Submodule ℂ W) :
    finrank ℂ ↥(F ⊔ range A) + finrank ℂ (F.comap A) = finrank ℂ F + finrank ℂ V := by
  have h_comap : finrank ℂ ↥(F ⊓ range A) + finrank ℂ (ker A) = finrank ℂ (F.comap A) := by
    rw [← (A.domRestrict (F.comap A)).finrank_range_add_finrank_ker, range_domRestrict,
      map_comap_eq, inf_comm, ker_domRestrict,
      (comapSubtypeEquivOfLe (ker_le_comap A : ker A ≤ F.comap A)).finrank_eq]
  have h_sup := finrank_sup_add_finrank_inf_eq F (range A)
  linarith [A.finrank_range_add_finrank_ker]

/-- One-step scalar gain inequality (Stage 1 centered bound and Stage 2 AM-GM bound). -/
lemma tight_gain_bounds (α ε : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hε : 0 ≤ ε) :
    1 - (ε + Real.sqrt (3 * ε)) - α ≤
      1 - (ε + min (Real.sqrt (α * (1 + ε))) (α + Real.sqrt (3 * α * ε))) ∧
    (1 - α) / 2 - 3 / 2 * ε ≤
      1 - (ε + min (Real.sqrt (α * (1 + ε))) (α + Real.sqrt (3 * α * ε))) := by
  have h1 : Real.sqrt (3 * α * ε) ≤ Real.sqrt (3 * ε) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have h2 : Real.sqrt (α * (1 + ε)) ≤ (α + (1 + ε)) / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (α - (1 + ε))]
  constructor
  · linarith [min_le_right (Real.sqrt (α * (1 + ε))) (α + Real.sqrt (3 * α * ε))]
  · linarith [min_le_left (Real.sqrt (α * (1 + ε))) (α + Real.sqrt (3 * α * ε))]

variable {B : Θ → V →ₗ[ℂ] W} {ε : ℝ}

/-- Stage 1 one-step contraction: if `q(F) ≥ c₁ = ε + √(3ε)`, there exists `s` such that
`q(F ⊔ range (B s)) - c₁ ≤ exp (-dim V / dim W) * (q(F) - c₁)`. -/
lemma IsTightSpread.exists_stage1_step (hB : IsTightSpread B ε) (hε : 0 ≤ ε)
    (hW : 0 < finrank ℂ W) (F : Submodule ℂ W)
    (hF : (ε + Real.sqrt (3 * ε)) * finrank ℂ W ≤ (finrank ℂ W - finrank ℂ F : ℝ)) :
    ∃ s : Θ,
      ((finrank ℂ W - finrank ℂ ↥(F ⊔ range (B s)) : ℝ) - (ε + Real.sqrt (3 * ε)) * finrank ℂ W) ≤
        exp (-(finrank ℂ V / (finrank ℂ W : ℝ))) *
          ((finrank ℂ W - finrank ℂ F : ℝ) - (ε + Real.sqrt (3 * ε)) * finrank ℂ W) := by
  obtain ⟨s, hs⟩ := hB F
  refine ⟨s, ?_⟩
  have hW' : (0 : ℝ) < finrank ℂ W := Nat.cast_pos.2 hW
  set d : ℝ := (finrank ℂ W : ℝ)
  set n : ℝ := (finrank ℂ V : ℝ)
  set α : ℝ := (finrank ℂ F : ℝ) / d
  set c₁ : ℝ := ε + Real.sqrt (3 * ε)
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hW'.le
  have hα1 : α ≤ 1 := (div_le_one hW').2 (Nat.cast_le.2 F.finrank_le)
  have hα_mul : (finrank ℂ F : ℝ) = α * d := (div_mul_cancel₀ _ hW'.ne').symm
  have h_add : (finrank ℂ ↥(F ⊔ range (B s)) : ℝ) + (finrank ℂ (F.comap (B s)) : ℝ) =
      (finrank ℂ F : ℝ) + n := by
    have hnat := finrank_sup_range_add_finrank_comap (B s) F
    dsimp only [n]
    exact_mod_cast hnat
  have h_gain := (tight_gain_bounds α ε hα0 hα1 hε).1
  have h_step_alg :
      (d - finrank ℂ ↥(F ⊔ range (B s)) : ℝ) - c₁ * d ≤
        (1 - n / d) * ((d - finrank ℂ F : ℝ) - c₁ * d) := by
    have h_diff_eq : (d - finrank ℂ F : ℝ) - c₁ * d = (1 - c₁ - α) * d := by
      rw [hα_mul]; ring
    have h_rhs : (1 - n / d) * ((1 - c₁ - α) * d) =
        (1 - c₁ - α) * d - (1 - c₁ - α) * n := by
      field_simp [hW'.ne']
    rw [h_diff_eq, h_rhs]
    have h_mul : (1 - c₁ - α) * n ≤ n - finrank ℂ (F.comap (B s)) := by
      have h1 : (1 - c₁ - α) * n ≤
          (1 - (ε + min (Real.sqrt (α * (1 + ε))) (α + Real.sqrt (3 * α * ε)))) * n :=
        mul_le_mul_of_nonneg_right h_gain (Nat.cast_nonneg _)
      linarith
    linarith [h_add, hα_mul]
  have h_exp : 1 - n / d ≤ exp (-(n / d)) := by
    linarith [add_one_le_exp (-(n / d))]
  have h_nonneg : 0 ≤ (d - finrank ℂ F : ℝ) - c₁ * d := by linarith
  exact h_step_alg.trans (mul_le_mul_of_nonneg_right h_exp h_nonneg)

/-- Stage 1 iterated `l` times from `⊥`: `#t ≤ l` translates bring missing share down to
`c₁ + exp (-l · n / d)`. -/
lemma IsTightSpread.exists_stage1_iter (hB : IsTightSpread B ε) (hε : 0 ≤ ε)
    (hW : 0 < finrank ℂ W) (l : ℕ) :
    ∃ t : Finset Θ, #t ≤ l ∧
      (finrank ℂ W - finrank ℂ ↥(⨆ s ∈ t, range (B s)) : ℝ) ≤
        ((ε + Real.sqrt (3 * ε)) + exp (-(l * (finrank ℂ V / (finrank ℂ W : ℝ))))) *
          finrank ℂ W := by
  classical
  have hW' : (0 : ℝ) < finrank ℂ W := Nat.cast_pos.2 hW
  set d : ℝ := (finrank ℂ W : ℝ)
  set r : ℝ := (finrank ℂ V : ℝ) / d
  set c₁ : ℝ := ε + Real.sqrt (3 * ε)
  let codim (t : Finset Θ) : ℝ := d - finrank ℂ ↥(⨆ s ∈ t, range (B s))
  induction l with
  | zero =>
    refine ⟨∅, le_rfl, ?_⟩
    have hc1 : 0 ≤ c₁ := by positivity
    have h0 : codim ∅ ≤ d := sub_le_self _ (Nat.cast_nonneg _)
    simp only [Nat.cast_zero, zero_mul, neg_zero, exp_zero]
    nlinarith
  | succ l ih =>
    obtain ⟨t, hcard, hcodim⟩ := ih
    obtain h_done | h_more := le_or_gt (codim t) (c₁ * d)
    · refine ⟨t, hcard.trans l.le_succ, ?_⟩
      have hexp_pos : 0 < exp (-((l + 1 : ℕ) * r)) := exp_pos _
      nlinarith
    · obtain ⟨s, hstep⟩ := hB.exists_stage1_step hε hW (⨆ i ∈ t, range (B i)) h_more.le
      refine ⟨insert s t, (card_insert_le s t).trans (by omega), ?_⟩
      have h_insert : ⨆ i ∈ insert s t, range (B i) = (⨆ i ∈ t, range (B i)) ⊔ range (B s) := by
        rw [Finset.iSup_insert, sup_comm]
      have h_rem : codim t - c₁ * d ≤ exp (-(l * r)) * d := by linarith
      have h_prod : exp (-r) * (codim t - c₁ * d) ≤ exp (-((l + 1 : ℕ) * r)) * d := by
        calc exp (-r) * (codim t - c₁ * d)
            ≤ exp (-r) * (exp (-(l * r)) * d) :=
              mul_le_mul_of_nonneg_left h_rem (exp_pos _).le
          _ = exp (-((l + 1 : ℕ) * r)) * d := by
              rw [← mul_assoc, ← exp_add]
              congr 2
              push_cast
              ring
      have hstep' : codim (insert s t) - c₁ * d ≤ exp (-r) * (codim t - c₁ * d) := by
        dsimp only [codim]
        rw [h_insert]
        exact hstep
      linarith

/-- Stage 2 one-step contraction: if `q(F) ≥ 3 ε`, there exists `s` such that
`q(F ⊔ range (B s)) - 3 ε ≤ exp (-dim V / (2 dim W)) * (q(F) - 3 ε)`. -/
lemma IsTightSpread.exists_stage2_step (hB : IsTightSpread B ε) (hε : 0 ≤ ε)
    (hW : 0 < finrank ℂ W) (F : Submodule ℂ W)
    (hF : 3 * ε * finrank ℂ W ≤ (finrank ℂ W - finrank ℂ F : ℝ)) :
    ∃ s : Θ,
      ((finrank ℂ W - finrank ℂ ↥(F ⊔ range (B s)) : ℝ) - 3 * ε * finrank ℂ W) ≤
        exp (-(finrank ℂ V / (2 * (finrank ℂ W : ℝ)))) *
          ((finrank ℂ W - finrank ℂ F : ℝ) - 3 * ε * finrank ℂ W) := by
  obtain ⟨s, hs⟩ := hB F
  refine ⟨s, ?_⟩
  have hW' : (0 : ℝ) < finrank ℂ W := Nat.cast_pos.2 hW
  set d : ℝ := (finrank ℂ W : ℝ)
  set n : ℝ := (finrank ℂ V : ℝ)
  set α : ℝ := (finrank ℂ F : ℝ) / d
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hW'.le
  have hα1 : α ≤ 1 := (div_le_one hW').2 (Nat.cast_le.2 F.finrank_le)
  have hα_mul : (finrank ℂ F : ℝ) = α * d := (div_mul_cancel₀ _ hW'.ne').symm
  have h_add : (finrank ℂ ↥(F ⊔ range (B s)) : ℝ) + (finrank ℂ (F.comap (B s)) : ℝ) =
      (finrank ℂ F : ℝ) + n := by
    have hnat := finrank_sup_range_add_finrank_comap (B s) F
    dsimp only [n]
    exact_mod_cast hnat
  have h_gain := (tight_gain_bounds α ε hα0 hα1 hε).2
  have h_step_alg :
      (d - finrank ℂ ↥(F ⊔ range (B s)) : ℝ) - 3 * ε * d ≤
        (1 - n / (2 * d)) * ((d - finrank ℂ F : ℝ) - 3 * ε * d) := by
    have h_diff_eq : (d - finrank ℂ F : ℝ) - 3 * ε * d = (1 - 3 * ε - α) * d := by
      rw [hα_mul]; ring
    have h_rhs : (1 - n / (2 * d)) * ((1 - 3 * ε - α) * d) =
        (1 - 3 * ε - α) * d - ((1 - α) / 2 - 3 / 2 * ε) * n := by
      field_simp [hW'.ne']
      ring
    rw [h_diff_eq, h_rhs]
    have h_mul : ((1 - α) / 2 - 3 / 2 * ε) * n ≤ n - finrank ℂ (F.comap (B s)) := by
      have h1 : ((1 - α) / 2 - 3 / 2 * ε) * n ≤
          (1 - (ε + min (Real.sqrt (α * (1 + ε))) (α + Real.sqrt (3 * α * ε)))) * n :=
        mul_le_mul_of_nonneg_right h_gain (Nat.cast_nonneg _)
      linarith
    linarith [h_add, hα_mul]
  have h_exp : 1 - n / (2 * d) ≤ exp (-(n / (2 * d))) := by
    linarith [add_one_le_exp (-(n / (2 * d)))]
  have h_nonneg : 0 ≤ (d - finrank ℂ F : ℝ) - 3 * ε * d := by linarith
  exact h_step_alg.trans (mul_le_mul_of_nonneg_right h_exp h_nonneg)

/-- Stage 2 iterated `l` times starting from any existing finite set `t₀` with missing share
at most `M * d`: adds at most `l` elements to reach missing share `≤ 3 ε + exp (-l · n / (2 d)) · M`. -/
lemma IsTightSpread.exists_stage2_iter (hB : IsTightSpread B ε) (hε : 0 ≤ ε)
    (hW : 0 < finrank ℂ W) (t₀ : Finset Θ) {M : ℝ} (hM : 0 ≤ M)
    (ht₀ : (finrank ℂ W - finrank ℂ ↥(⨆ s ∈ t₀, range (B s)) : ℝ) ≤ (3 * ε + M) * finrank ℂ W)
    (l : ℕ) :
    ∃ t : Finset Θ, #t ≤ #t₀ + l ∧
      (finrank ℂ W - finrank ℂ ↥(⨆ s ∈ t, range (B s)) : ℝ) ≤
        (3 * ε + exp (-(l * (finrank ℂ V / (2 * (finrank ℂ W : ℝ))))) * M) * finrank ℂ W := by
  classical
  have hW' : (0 : ℝ) < finrank ℂ W := Nat.cast_pos.2 hW
  set d : ℝ := (finrank ℂ W : ℝ)
  set r₂ : ℝ := (finrank ℂ V : ℝ) / (2 * d)
  let codim (t : Finset Θ) : ℝ := d - finrank ℂ ↥(⨆ s ∈ t, range (B s))
  induction l with
  | zero =>
    refine ⟨t₀, by omega, ?_⟩
    simpa [codim] using ht₀
  | succ l ih =>
    obtain ⟨t, hcard, hcodim⟩ := ih
    obtain h_done | h_more := le_or_gt (codim t) (3 * ε * d)
    · refine ⟨t, by omega, ?_⟩
      have hpos : 0 ≤ exp (-((l + 1 : ℕ) * r₂)) * M := mul_nonneg (exp_pos _).le hM
      nlinarith
    · obtain ⟨s, hstep⟩ := hB.exists_stage2_step hε hW (⨆ i ∈ t, range (B i)) h_more.le
      refine ⟨insert s t, (card_insert_le s t).trans (by omega), ?_⟩
      have h_insert : ⨆ i ∈ insert s t, range (B i) = (⨆ i ∈ t, range (B i)) ⊔ range (B s) := by
        rw [Finset.iSup_insert, sup_comm]
      have h_rem : codim t - 3 * ε * d ≤ exp (-(l * r₂)) * M * d := by linarith
      have h_prod : exp (-r₂) * (codim t - 3 * ε * d) ≤
          exp (-((l + 1 : ℕ) * r₂)) * M * d := by
        calc exp (-r₂) * (codim t - 3 * ε * d)
            ≤ exp (-r₂) * (exp (-(l * r₂)) * M * d) :=
              mul_le_mul_of_nonneg_left h_rem (exp_pos _).le
          _ = exp (-((l + 1 : ℕ) * r₂)) * M * d := by
              have hmul : exp (-r₂) * (exp (-(l * r₂)) * M * d) =
                  (exp (-r₂) * exp (-(l * r₂))) * M * d := by ring
              rw [hmul, ← exp_add]
              congr 3
              push_cast
              ring
      have hstep' : codim (insert s t) - 3 * ε * d ≤ exp (-r₂) * (codim t - 3 * ε * d) := by
        dsimp only [codim]
        rw [h_insert]
        exact hstep
      linarith

/-- **Master two-stage greedy covering theorem.**
For any `0 < ε` with `c₁ = ε + √(3 ε) ≤ 1` and any target missing share `δ > 3 ε` with
`δ - 3 ε ≤ 2 c₁`, there is a finite translate set `t` covering at least `(1 - δ) dim W` with
`#t · dim V ≤ log (4 c₁ / (δ - 3 ε)²) · dim W + 2 · dim V`. -/
theorem IsTightSpread.exists_few_two_stage_master [Nontrivial V]
    (hB : IsTightSpread B ε) (hW : 0 < finrank ℂ W)
    {δ : ℝ} (hε : 0 < ε) (hc1_le : ε + Real.sqrt (3 * ε) ≤ 1)
    (hδ_gt : 3 * ε < δ) (hδ_le : δ - 3 * ε ≤ 2 * (ε + Real.sqrt (3 * ε))) :
    ∃ t : Finset Θ,
      (#t : ℝ) * finrank ℂ V ≤
        log (4 * (ε + Real.sqrt (3 * ε)) / (δ - 3 * ε) ^ 2) * finrank ℂ W + 2 * finrank ℂ V ∧
      (1 - δ) * finrank ℂ W ≤ finrank ℂ ↥(⨆ s ∈ t, range (B s)) := by
  have hW' : (0 : ℝ) < finrank ℂ W := Nat.cast_pos.2 hW
  have hV' : (0 : ℝ) < finrank ℂ V := Nat.cast_pos.2 Module.finrank_pos
  set d : ℝ := (finrank ℂ W : ℝ)
  set n : ℝ := (finrank ℂ V : ℝ)
  set r : ℝ := n / d
  set c₁ : ℝ := ε + Real.sqrt (3 * ε)
  have hr_pos : 0 < r := div_pos hV' hW'
  have hc1_pos : 0 < c₁ := by positivity
  have hδ_sub_pos : 0 < δ - 3 * ε := sub_pos.2 hδ_gt
  -- Stage 1: choose `l₁ = ⌈log (c₁⁻¹) / r⌉₊` to reach missing share `≤ 2 c₁`.
  have hlog1_nonneg : 0 ≤ log c₁⁻¹ :=
    log_nonneg ((one_le_inv₀ hc1_pos).2 hc1_le)
  set l₁ : ℕ := ⌈log c₁⁻¹ / r⌉₊
  have hl1_ge : log c₁⁻¹ ≤ l₁ * r := (div_le_iff₀ hr_pos).1 (Nat.le_ceil _)
  have hl1_le : (l₁ : ℝ) * r ≤ log c₁⁻¹ + r := by
    calc (l₁ : ℝ) * r ≤ (log c₁⁻¹ / r + 1) * r :=
          mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg hlog1_nonneg hr_pos.le)).le hr_pos.le
      _ = log c₁⁻¹ + r := by field_simp [hr_pos.ne']
  obtain ⟨t₁, ht1_card, ht1_codim⟩ := hB.exists_stage1_iter hε.le hW l₁
  have hexp1 : exp (-(l₁ * r)) ≤ c₁ := by
    rwa [← le_log_iff_exp_le hc1_pos, _root_.neg_le, ← log_inv]
  have ht1_le : (d - finrank ℂ ↥(⨆ s ∈ t₁, range (B s)) : ℝ) ≤ (3 * ε + 2 * c₁) * d := by
    have h1 : (c₁ + exp (-(l₁ * r))) * d ≤ (2 * c₁) * d := by nlinarith
    have h2 : (2 * c₁) * d ≤ (3 * ε + 2 * c₁) * d := by nlinarith
    exact ht1_codim.trans (h1.trans h2)
  -- Stage 2: choose `l₂ = ⌈log (2 c₁ / (δ - 3 ε)) / (r / 2)⌉₊` to reach missing share `≤ δ`.
  set r₂ : ℝ := n / (2 * d)
  have hr2_pos : 0 < r₂ := by positivity
  have hr2_eq : 2 * r₂ = r := by
    simp only [r₂, r]
    field_simp [hW'.ne']
  have hratio_ge1 : 1 ≤ 2 * c₁ / (δ - 3 * ε) := (one_le_div hδ_sub_pos).2 hδ_le
  have hlog2_nonneg : 0 ≤ log (2 * c₁ / (δ - 3 * ε)) := log_nonneg hratio_ge1
  set l₂ : ℕ := ⌈log (2 * c₁ / (δ - 3 * ε)) / r₂⌉₊
  have hl2_ge : log (2 * c₁ / (δ - 3 * ε)) ≤ l₂ * r₂ := (div_le_iff₀ hr2_pos).1 (Nat.le_ceil _)
  have hl2_le : (l₂ : ℝ) * r₂ ≤ log (2 * c₁ / (δ - 3 * ε)) + r₂ := by
    calc (l₂ : ℝ) * r₂ ≤ (log (2 * c₁ / (δ - 3 * ε)) / r₂ + 1) * r₂ :=
          mul_le_mul_of_nonneg_right
            (Nat.ceil_lt_add_one (div_nonneg hlog2_nonneg hr2_pos.le)).le hr2_pos.le
      _ = log (2 * c₁ / (δ - 3 * ε)) + r₂ := by field_simp [hr2_pos.ne']
  obtain ⟨t, ht_card, ht_codim⟩ :=
    hB.exists_stage2_iter hε.le hW t₁ (M := 2 * c₁) (by positivity) ht1_le l₂
  have hexp2 : exp (-(l₂ * r₂)) * (2 * c₁) ≤ δ - 3 * ε := by
    have h_pos_ratio : 0 < (δ - 3 * ε) / (2 * c₁) := by positivity
    have h_le : exp (-(l₂ * r₂)) ≤ (δ - 3 * ε) / (2 * c₁) := by
      rw [← le_log_iff_exp_le h_pos_ratio, _root_.neg_le, ← log_inv, inv_div]
      exact hl2_ge
    exact (le_div_iff₀ (by positivity)).1 h_le
  refine ⟨t, ?_, ?_⟩
  · -- Cardinality bound: `(l₁ + l₂) * n ≤ log(4 c₁ / (δ - 3ε)²) * d + 2 * n`.
    have hlog_comb : log c₁⁻¹ + 2 * log (2 * c₁ / (δ - 3 * ε)) =
        log (4 * c₁ / (δ - 3 * ε) ^ 2) := by
      rw [log_inv, log_div (by positivity) hδ_sub_pos.ne',
        log_div (by positivity) (pow_ne_zero 2 hδ_sub_pos.ne'),
        log_mul (by norm_num) hc1_pos.ne', log_mul (by norm_num) hc1_pos.ne',
        log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
      push_cast
      ring
    have hcard_le : (#t : ℝ) ≤ (l₁ : ℝ) + (l₂ : ℝ) := by
      exact_mod_cast ht_card.trans (Nat.add_le_add_right ht1_card l₂)
    have hl_sum : ((l₁ : ℝ) + (l₂ : ℝ)) * r ≤ log (4 * c₁ / (δ - 3 * ε) ^ 2) + 2 * r := by
      have hl2_r : (l₂ : ℝ) * r = 2 * ((l₂ : ℝ) * r₂) := by rw [← hr2_eq]; ring
      linarith [hl1_le, hl2_le, hl2_r, hlog_comb, hr2_eq]
    calc (#t : ℝ) * n ≤ ((l₁ : ℝ) + (l₂ : ℝ)) * n :=
          mul_le_mul_of_nonneg_right hcard_le hV'.le
      _ = (((l₁ : ℝ) + (l₂ : ℝ)) * r) * d := by
          simp only [r]; field_simp [hW'.ne']
      _ ≤ (log (4 * c₁ / (δ - 3 * ε) ^ 2) + 2 * r) * d :=
          mul_le_mul_of_nonneg_right hl_sum hW'.le
      _ = log (4 * c₁ / (δ - 3 * ε) ^ 2) * d + 2 * n := by
          simp only [r]; field_simp [hW'.ne']
  · -- Dimension bound: `(1 - δ) * d ≤ dim (⨆ s ∈ t, range (B s))`.
    have h_le : (3 * ε + exp (-(l₂ * r₂)) * (2 * c₁)) * d ≤ δ * d := by nlinarith
    linarith [ht_codim.trans h_le]

/-- **Flagship Corollary 1 (General `δ = 16 ε` regime): leading constant `3/2` vs. public `5/2`.**
Under the exact hypotheses of `New.IsSpread.exists_few_le_finrank_iSup_range`,
`#t · dim V ≤ (3/2) · log (ε⁻¹) · dim W + 2 · dim V` translates span at least `(1 - 16 ε) dim W`. -/
theorem IsTightSpread.exists_few_le_finrank_iSup_range_tight [Nontrivial V]
    (hB : IsTightSpread B ε) (hW : 0 < finrank ℂ W) (hε : 0 < ε) (hε_lt : ε < 1 / 16) :
    ∃ t : Finset Θ,
      (#t : ℝ) * finrank ℂ V ≤ (3 / 2 * log ε⁻¹) * finrank ℂ W + 2 * finrank ℂ V ∧
      (1 - 16 * ε) * finrank ℂ W ≤ finrank ℂ ↥(⨆ s ∈ t, range (B s)) := by
  have hsqrt_lt : Real.sqrt ε < 1 / 4 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith
  have hsqrt3_le : Real.sqrt 3 ≤ 7 / 4 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hc1_le_2sqrt : ε + Real.sqrt (3 * ε) ≤ 2 * Real.sqrt ε := by
    have h_eps : ε ≤ (1 / 4) * Real.sqrt ε := by
      have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
      nlinarith [Real.sqrt_nonneg ε]
    have h_3eps : Real.sqrt (3 * ε) ≤ (7 / 4) * Real.sqrt ε := by
      rw [Real.sqrt_mul (by norm_num)]
      exact mul_le_mul_of_nonneg_right hsqrt3_le (Real.sqrt_nonneg ε)
    linarith
  have hc1_le1 : ε + Real.sqrt (3 * ε) ≤ 1 := by linarith
  have hδ_le : 16 * ε - 3 * ε ≤ 2 * (ε + Real.sqrt (3 * ε)) := by
    have h_eps_le : 11 * ε ≤ 2 * Real.sqrt (3 * ε) := by
      have hsq : (11 * ε) ^ 2 ≤ (2 * Real.sqrt (3 * ε)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        nlinarith
      nlinarith [Real.sqrt_nonneg (3 * ε)]
    linarith
  obtain ⟨t, ht_card, ht_dim⟩ :=
    hB.exists_few_two_stage_master hW hε hc1_le1 (by linarith) hδ_le
  refine ⟨t, ht_card.trans ?_, ht_dim⟩
  have harg_le : 4 * (ε + Real.sqrt (3 * ε)) / (16 * ε - 3 * ε) ^ 2 ≤
      (ε⁻¹) * Real.sqrt ε⁻¹ := by
    have hnum : 4 * (ε + Real.sqrt (3 * ε)) ≤ 8 * Real.sqrt ε := by linarith
    have hden : (16 * ε - 3 * ε) ^ 2 = 169 * ε ^ 2 := by ring
    rw [hden, div_le_iff₀ (by positivity)]
    have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
    have hsqrt_inv : Real.sqrt ε⁻¹ = (Real.sqrt ε)⁻¹ := Real.sqrt_inv ε
    rw [hsqrt_inv]
    have hsimp : ε⁻¹ * (Real.sqrt ε)⁻¹ * (169 * ε ^ 2) = 169 * Real.sqrt ε := by
      have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
      field_simp [hε.ne', hne]
      nlinarith [hsq]
    rw [hsimp]
    nlinarith [Real.sqrt_nonneg ε]
  have hlog_le : log (4 * (ε + Real.sqrt (3 * ε)) / (16 * ε - 3 * ε) ^ 2) ≤
      3 / 2 * log ε⁻¹ := by
    calc log (4 * (ε + Real.sqrt (3 * ε)) / (16 * ε - 3 * ε) ^ 2)
        ≤ log (ε⁻¹ * Real.sqrt ε⁻¹) :=
          log_le_log (div_pos (by positivity) (pow_pos (by linarith) 2)) harg_le
      _ = log ε⁻¹ + log (Real.sqrt ε⁻¹) :=
          log_mul (inv_ne_zero hε.ne') (Real.sqrt_pos.2 (inv_pos.2 hε)).ne'
      _ = 3 / 2 * log ε⁻¹ := by
          rw [log_sqrt (inv_nonneg.2 hε.le)]
          ring
  have hW_nonneg : (0 : ℝ) ≤ finrank ℂ W := Nat.cast_nonneg _
  nlinarith

/-- **Flagship Corollary 2 (Poincaré `ε = 9 / b^4`, `δ = 2 / b^2` regime): leading constant `1`
in `log (b^2)` vs. public `5/2`.**
For `b ≥ 10`, `#t · dim V ≤ (log (b^2) + log 9) · dim W + 2 · dim V` translates span at least
`(1 - 2 / b^2) · dim W`. -/
theorem IsTightSpread.exists_few_b4_regime [Nontrivial V]
    {b : ℝ} (hb : 10 ≤ b)
    (hB : IsTightSpread B (9 / b ^ 4)) (hW : 0 < finrank ℂ W) :
    ∃ t : Finset Θ,
      (#t : ℝ) * finrank ℂ V ≤ (log (b ^ 2) + log 9) * finrank ℂ W + 2 * finrank ℂ V ∧
      (1 - 2 / b ^ 2) * finrank ℂ W ≤ finrank ℂ ↥(⨆ s ∈ t, range (B s)) := by
  have hb_pos : 0 < b := by linarith
  have hb2_pos : 0 < b ^ 2 := by positivity
  have hb4_pos : 0 < b ^ 4 := by positivity
  have hε_pos : 0 < 9 / b ^ 4 := by positivity
  have hsqrt27 : Real.sqrt 27 ≤ 26 / 5 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hsqrt_term : Real.sqrt (3 * (9 / b ^ 4)) = Real.sqrt 27 / b ^ 2 := by
    rw [show 3 * (9 / b ^ 4) = 27 / (b ^ 2) ^ 2 by ring,
      Real.sqrt_div (by norm_num), Real.sqrt_sq hb2_pos.le]
  have hc1_le : 9 / b ^ 4 + Real.sqrt (3 * (9 / b ^ 4)) ≤ 6 / b ^ 2 := by
    rw [hsqrt_term]
    rw [show (6 : ℝ) / b ^ 2 = (6 * b ^ 2) / b ^ 4 by field_simp [hb_pos.ne']]
    rw [show Real.sqrt 27 / b ^ 2 = (Real.sqrt 27 * b ^ 2) / b ^ 4 by field_simp [hb_pos.ne']]
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hb4_pos.le
    nlinarith [hsqrt27]
  have hc1_le1 : 9 / b ^ 4 + Real.sqrt (3 * (9 / b ^ 4)) ≤ 1 := by
    refine hc1_le.trans ?_
    rw [div_le_one hb2_pos]
    nlinarith
  have hδ_gt : 3 * (9 / b ^ 4) < 2 / b ^ 2 := by
    rw [show 3 * (9 / b ^ 4) = 27 / b ^ 4 by ring,
      show (2 : ℝ) / b ^ 2 = (2 * b ^ 2) / b ^ 4 by field_simp [hb_pos.ne']]
    exact div_lt_div_of_pos_right (by nlinarith) hb4_pos
  have hδ_ge : (17 / 10 : ℝ) / b ^ 2 ≤ 2 / b ^ 2 - 3 * (9 / b ^ 4) := by
    rw [show (17 / 10 : ℝ) / b ^ 2 = (17 / 10 * b ^ 2) / b ^ 4 by field_simp [hb_pos.ne'],
      show (2 : ℝ) / b ^ 2 = (2 * b ^ 2) / b ^ 4 by field_simp [hb_pos.ne'],
      show 3 * (9 / b ^ 4) = 27 / b ^ 4 by ring, ← sub_div]
    refine div_le_div_of_nonneg_right ?_ hb4_pos.le
    nlinarith
  have hδ_le : 2 / b ^ 2 - 3 * (9 / b ^ 4) ≤
      2 * (9 / b ^ 4 + Real.sqrt (3 * (9 / b ^ 4))) := by
    rw [hsqrt_term]
    have hsqrt27_ge : (5 : ℝ) ≤ Real.sqrt 27 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]
      norm_num
    have h1 : (2 : ℝ) / b ^ 2 ≤ 2 * (Real.sqrt 27 / b ^ 2) := by
      have : (2 : ℝ) ≤ 2 * Real.sqrt 27 := by linarith
      simpa [mul_div_assoc] using div_le_div_of_nonneg_right this hb2_pos.le
    linarith
  obtain ⟨t, ht_card, ht_dim⟩ :=
    hB.exists_few_two_stage_master hW hε_pos hc1_le1 hδ_gt hδ_le
  refine ⟨t, ht_card.trans ?_, ht_dim⟩
  have harg_le : 4 * (9 / b ^ 4 + Real.sqrt (3 * (9 / b ^ 4))) /
      (2 / b ^ 2 - 3 * (9 / b ^ 4)) ^ 2 ≤ 9 * b ^ 2 := by
    have hnum : 4 * (9 / b ^ 4 + Real.sqrt (3 * (9 / b ^ 4))) ≤ 24 / b ^ 2 := by
      calc 4 * (9 / b ^ 4 + Real.sqrt (3 * (9 / b ^ 4)))
          ≤ 4 * (6 / b ^ 2) := by linarith [hc1_le]
        _ = 24 / b ^ 2 := by ring
    have hden : ((17 / 10 : ℝ) / b ^ 2) ^ 2 ≤ (2 / b ^ 2 - 3 * (9 / b ^ 4)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hδ_ge 2
    calc 4 * (9 / b ^ 4 + Real.sqrt (3 * (9 / b ^ 4))) / (2 / b ^ 2 - 3 * (9 / b ^ 4)) ^ 2
        ≤ (24 / b ^ 2) / ((17 / 10 : ℝ) / b ^ 2) ^ 2 := by
          gcongr
      _ = (2400 / 289 : ℝ) * b ^ 2 := by
          field_simp [hb_pos.ne']
          ring
      _ ≤ 9 * b ^ 2 := by nlinarith
  have hlog_le : log (4 * (9 / b ^ 4 + Real.sqrt (3 * (9 / b ^ 4))) /
      (2 / b ^ 2 - 3 * (9 / b ^ 4)) ^ 2) ≤ log (b ^ 2) + log 9 := by
    calc log (4 * (9 / b ^ 4 + Real.sqrt (3 * (9 / b ^ 4))) /
          (2 / b ^ 2 - 3 * (9 / b ^ 4)) ^ 2)
        ≤ log (9 * b ^ 2) := log_le_log (by positivity) harg_le
      _ = log 9 + log (b ^ 2) := log_mul (by norm_num) hb2_pos.ne'
      _ = log (b ^ 2) + log 9 := add_comm _ _
  have hW_nonneg : (0 : ℝ) ≤ finrank ℂ W := Nat.cast_nonneg _
  nlinarith

end TwoStageCovering

end FewTranslatesBypass

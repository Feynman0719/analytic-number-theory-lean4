import Mathlib

/-!
# Strengthened Independent Proof of `New.isSpread_of_second_moment`

This module provides a self-contained, independent proof and explicit quantitative strengthening of
`New.isSpread_of_second_moment` (from `grh/src/New/Spanning/SecondMoment/FewTranslates.lean`).

## Main results
1. `FewTranslatesBypass.isSpread_tight_of_second_moment`:
   Under the exact hypotheses of `New.isSpread_of_second_moment`, for every subspace `W₀` of
   `range pr₀` with dimension share `α = dim W₀ / dim (range pr₀)`, there exists `s : Γ` such that
   `dim (comap (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) W₀) ≤ (ε + min (√(α(1+ε))) (α + √(3αε))) · dim S`.
   At `ε = 0`, this lowers the original bound `(1 + α) / 2` all the way to the sharp value `α`.
2. `FewTranslatesBypass.isSpread_of_second_moment`:
   Exact drop-in corollary recovering `IsSpread (fun s ↦ pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) (3/2 * ε)`
   via AM-GM `√(α(1+ε)) ≤ (1 + α + ε) / 2`.
3. `FewTranslatesBypass.isSpread_tight_eq_at_id`:
   Sharpness witness at `B = id`, `pr₀ = id`, `Γ = PUnit`, `ε = 0` where equality holds for every
   subspace `W₀`.
-/

open Module LinearMap Finset Submodule Complex
open scoped InnerProductSpace BigOperators

namespace FewTranslatesBypass

section Definitions

/-- Exact definition of `New.IsSpread` from `FewTranslates.lean`. -/
def IsSpread {Θ V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommMonoid W] [Module ℂ W]
    (B : Θ → V →ₗ[ℂ] W) (η : ℝ) : Prop :=
  ∀ F : Submodule ℂ W, let α : ℝ := finrank ℂ F / finrank ℂ W
  ∃ s : Θ, finrank ℂ (comap (B s) F) ≤ ((1 + α) / 2 + η) * finrank ℂ V

variable {S T : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]

/-- Exact definition of `New.hilbertSchmidtVector`. -/
noncomputable def hilbertSchmidtVector : (S →ₗ[ℂ] T) →ₗ[ℂ] PiLp 2 fun _ : Fin (finrank ℂ S) ↦
    T where
  toFun A := WithLp.toLp 2 fun i ↦ A (stdOrthonormalBasis ℂ S i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Exact definition of `New.hilbertSchmidtNorm`. -/
noncomputable def hilbertSchmidtNorm (A : S →ₗ[ℂ] T) : ℝ := ‖hilbertSchmidtVector A‖

/-- Exact definition of `New.orthoProj`. -/
noncomputable def orthoProj (U : Submodule ℂ S) : S →ₗ[ℂ] S := U.starProjection

/-- Exact definition of `New.IsNearIsometry`. -/
def IsNearIsometry (A : S →ₗ[ℂ] T) (ε : ℝ) : Prop :=
  ∀ U : Submodule ℂ S, finrank ℂ U - ε * finrank ℂ S ≤ hilbertSchmidtNorm (A ∘ₗ orthoProj U) ^ 2

end Definitions

section HilbertSchmidtHelpers

variable {S T T' : Type}
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  [NormedAddCommGroup T'] [InnerProductSpace ℂ T'] [FiniteDimensional ℂ T']

omit [FiniteDimensional ℂ T] in
lemma hilbertSchmidtNorm_nonneg (A : S →ₗ[ℂ] T) : 0 ≤ hilbertSchmidtNorm A := norm_nonneg _

lemma inner_hilbertSchmidtVector (A B : S →ₗ[ℂ] T) :
    ⟪hilbertSchmidtVector A, hilbertSchmidtVector B⟫_ℂ = trace ℂ S (A.adjoint ∘ₗ B) := by
  rw [trace_eq_sum_inner _ (stdOrthonormalBasis ℂ S), PiLp.inner_apply]
  exact sum_congr rfl fun i _ ↦ (adjoint_inner_right A _ _).symm

lemma hilbertSchmidtNorm_sq_eq_trace (A : S →ₗ[ℂ] T) :
    ((hilbertSchmidtNorm A ^ 2 : ℝ) : ℂ) = trace ℂ S (A.adjoint ∘ₗ A) := by
  simp [← inner_hilbertSchmidtVector, hilbertSchmidtNorm, inner_self_eq_norm_sq_to_K]

lemma hilbertSchmidtNorm_sq_eq_sum {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ S)
    (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A ^ 2 = ∑ i : ι, ‖A (b i)‖ ^ 2 := by
  apply ofReal_injective
  rw [hilbertSchmidtNorm_sq_eq_trace, trace_eq_sum_inner _ b, ofReal_sum]
  simp [inner_self_eq_norm_sq_to_K, adjoint_inner_right]

lemma hilbertSchmidtNorm_adjoint (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm A.adjoint = hilbertSchmidtNorm A := by
  rw [← sq_eq_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _), ← ofReal_inj,
    hilbertSchmidtNorm_sq_eq_trace, hilbertSchmidtNorm_sq_eq_trace, adjoint_adjoint,
    trace_comp_comm']

lemma hilbertSchmidtNorm_le_of_norm_le {A : S →ₗ[ℂ] T} {B : S →ₗ[ℂ] T'}
    (h_le : ∀ x : S, ‖A x‖ ≤ ‖B x‖) :
    hilbertSchmidtNorm A ≤ hilbertSchmidtNorm B := by
  rw [← sq_le_sq₀ (hilbertSchmidtNorm_nonneg _) (hilbertSchmidtNorm_nonneg _),
    hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S),
    hilbertSchmidtNorm_sq_eq_sum (stdOrthonormalBasis ℂ S)]
  exact sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (h_le _) 2

lemma adjoint_orthoProj (U : Submodule ℂ S) : (orthoProj U).adjoint = orthoProj U :=
  U.starProjection_isSymmetric.adjoint_eq

lemma orthoProj_comp_self (U : Submodule ℂ S) : orthoProj U ∘ₗ orthoProj U = orthoProj U :=
  LinearMap.ext fun x ↦ Submodule.starProjection_eq_self_iff.2 (U.starProjection_apply_mem x)

lemma hilbertSchmidtNorm_orthoProj_sq (U : Submodule ℂ S) :
    hilbertSchmidtNorm (orthoProj U) ^ 2 = finrank ℂ U := by
  have h_proj : IsProj U (orthoProj U) :=
    ⟨U.starProjection_apply_mem, fun _ ↦ Submodule.starProjection_eq_self_iff.2⟩
  apply ofReal_injective
  rw [hilbertSchmidtNorm_sq_eq_trace, adjoint_orthoProj, orthoProj_comp_self, h_proj.trace,
    ofReal_natCast]

lemma hilbertSchmidtNorm_comp_orthoProj_le (A : S →ₗ[ℂ] T) (U : Submodule ℂ S) :
    hilbertSchmidtNorm (A ∘ₗ orthoProj U) ≤ hilbertSchmidtNorm A := by
  rw [← hilbertSchmidtNorm_adjoint (A ∘ₗ orthoProj U), ← hilbertSchmidtNorm_adjoint A, adjoint_comp,
    adjoint_orthoProj]
  exact hilbertSchmidtNorm_le_of_norm_le fun x ↦ U.norm_starProjection_apply_le (A.adjoint x)

lemma hilbertSchmidtNorm_orthoProj_comp_sq (W : Submodule ℂ T) (A : S →ₗ[ℂ] T) :
    hilbertSchmidtNorm (orthoProj W ∘ₗ A) ^ 2 =
      re ⟪hilbertSchmidtVector (orthoProj W), hilbertSchmidtVector (A ∘ₗ A.adjoint)⟫_ℂ := by
  set p : T →ₗ[ℂ] T := orthoProj W
  have h_adjoint : (p ∘ₗ A).adjoint ∘ₗ (p ∘ₗ A) = A.adjoint ∘ₗ p ∘ₗ A := by
    rw [adjoint_comp, adjoint_orthoProj, comp_assoc, ← comp_assoc A p, orthoProj_comp_self]
  rw [inner_hilbertSchmidtVector, adjoint_orthoProj, ← comp_assoc, trace_comp_comm', ← h_adjoint,
    ← hilbertSchmidtNorm_sq_eq_trace, ofReal_re]

omit [FiniteDimensional ℂ T] in
lemma norm_sq_eq_add_of_isSymmetricProjection {pr : T →ₗ[ℂ] T} (hpr : pr.IsSymmetricProjection)
    (y : T) : ‖y‖ ^ 2 = ‖pr y‖ ^ 2 + ‖(1 - pr) y‖ ^ 2 := by
  have h_orth : ⟪pr y, (1 - pr) y⟫_ℂ = 0 := by
    rw [hpr.isSymmetric, ← mul_apply_eq_comp, hpr.isIdempotentElem.mul_one_sub_self,
      LinearMap.zero_apply, inner_zero_right]
  simpa [sq] using norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h_orth

omit [FiniteDimensional ℂ T] in
lemma norm_apply_le_of_isSymmetricProjection {pr : T →ₗ[ℂ] T} (hpr : pr.IsSymmetricProjection)
    (y : T) : ‖pr y‖ ≤ ‖y‖ := by
  have hsq : ‖pr y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
    linarith [norm_sq_eq_add_of_isSymmetricProjection hpr y, sq_nonneg ‖(1 - pr) y‖]
  nlinarith [norm_nonneg (pr y), norm_nonneg y]

/-- Key contraction lemma solving the pre-projection second-moment bottleneck:
for any symmetric projection `pr` on `T`, `‖pr ∘ A ∘ pr‖_HS ≤ ‖A‖_HS`. -/
lemma hilbertSchmidtNorm_proj_comp_proj_le {pr : T →ₗ[ℂ] T} (hpr : pr.IsSymmetricProjection)
    (A : T →ₗ[ℂ] T) :
    hilbertSchmidtNorm (pr ∘ₗ A ∘ₗ pr) ≤ hilbertSchmidtNorm A := by
  have h1 : hilbertSchmidtNorm (pr ∘ₗ (A ∘ₗ pr)) ≤ hilbertSchmidtNorm (A ∘ₗ pr) :=
    hilbertSchmidtNorm_le_of_norm_le fun x ↦ norm_apply_le_of_isSymmetricProjection hpr _
  have h2 : hilbertSchmidtNorm (A ∘ₗ pr) ≤ hilbertSchmidtNorm A := by
    rw [← hilbertSchmidtNorm_adjoint (A ∘ₗ pr), ← hilbertSchmidtNorm_adjoint A, adjoint_comp,
      hpr.isSymmetric.adjoint_eq]
    exact hilbertSchmidtNorm_le_of_norm_le fun x ↦ norm_apply_le_of_isSymmetricProjection hpr _
  exact h1.trans h2

lemma hilbertSchmidtNorm_isSymmetricProjection_sq {pr : T →ₗ[ℂ] T}
    (hpr : pr.IsSymmetricProjection) :
    hilbertSchmidtNorm pr ^ 2 = finrank ℂ (range pr) := by
  have h_proj : IsProj (range pr) pr :=
    ⟨fun x ↦ mem_range_self pr x, fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx
      exact LinearMap.congr_fun hpr.isIdempotentElem.eq y⟩
  apply ofReal_injective
  rw [hilbertSchmidtNorm_sq_eq_trace, hpr.isSymmetric.adjoint_eq,
    show pr ∘ₗ pr = pr from hpr.isIdempotentElem.eq, h_proj.trace, ofReal_natCast]

lemma inner_sum_sum_eq_card_mul {Γ H : Type*} [Group Γ] [Fintype Γ]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {u : Γ → H} (f : Γ → ℂ) (hf : ∀ s t : Γ, ⟪u s, u t⟫_ℂ = f (s⁻¹ * t)) :
    ⟪∑ s : Γ, u s, ∑ t : Γ, u t⟫_ℂ = Fintype.card Γ * ∑ s : Γ, f s := by
  rw [sum_inner]
  have hrow (s : Γ) : ⟪u s, ∑ t : Γ, u t⟫_ℂ = ∑ r : Γ, f r := by
    rw [inner_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft s⁻¹) _ _ fun t ↦ ?_
    exact hf s t
  simp [hrow]

variable {Γ : Type} [Group Γ] {ρ : Representation ℂ Γ T}

lemma adjoint_rep_of_unitary (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) (s : Γ) :
    (ρ s).adjoint = ρ s⁻¹ := by
  refine ((eq_adjoint_iff _ _).2 fun x y ↦ ?_).symm
  rw [← hρ s, ρ.self_inv_apply]

lemma inner_hilbertSchmidtVector_translate
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) (B : S →ₗ[ℂ] T) (s t : Γ) :
    ⟪hilbertSchmidtVector ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint),
      hilbertSchmidtVector ((ρ t ∘ₗ B) ∘ₗ (ρ t ∘ₗ B).adjoint)⟫_ℂ =
      (hilbertSchmidtNorm (B.adjoint ∘ₗ ρ (s⁻¹ * t) ∘ₗ B) ^ 2 : ℝ) := by
  set X : S →ₗ[ℂ] T := ρ s ∘ₗ B with hX
  set Y : S →ₗ[ℂ] T := ρ t ∘ₗ B with hY
  have h_factor : B.adjoint ∘ₗ ρ (s⁻¹ * t) ∘ₗ B = X.adjoint ∘ₗ Y := by
    simp [hX, hY, adjoint_comp, adjoint_rep_of_unitary hρ, End.mul_eq_comp, comp_assoc]
  rw [h_factor, hilbertSchmidtNorm_sq_eq_trace, inner_hilbertSchmidtVector]
  calc trace ℂ T ((X ∘ₗ X.adjoint).adjoint ∘ₗ Y ∘ₗ Y.adjoint)
      = trace ℂ T (((X ∘ₗ X.adjoint) ∘ₗ Y) ∘ₗ Y.adjoint) := by
        rw [adjoint_comp, adjoint_adjoint, comp_assoc _ Y]
    _ = trace ℂ S (Y.adjoint ∘ₗ (X ∘ₗ X.adjoint) ∘ₗ Y) := trace_comp_comm' _ _
    _ = trace ℂ S ((X.adjoint ∘ₗ Y).adjoint ∘ₗ X.adjoint ∘ₗ Y) := by
        simp only [adjoint_comp, adjoint_adjoint, comp_assoc]

end HilbertSchmidtHelpers

section MainTheorems

variable {Γ S T : Type} [Group Γ] [Fintype Γ]
  [NormedAddCommGroup S] [InnerProductSpace ℂ S] [FiniteDimensional ℂ S]
  [NormedAddCommGroup T] [InnerProductSpace ℂ T] [FiniteDimensional ℂ T]
  {ρ : Representation ℂ Γ T}

/-- **Strengthened one-translate theorem.**
Preserving the scalar component `(n/d) · pr₀` of the averaged operator `Y = |Γ|⁻¹ ∑ s B₀ B₀* s⁻¹`
yields the strictly tighter upper bound
`dim (comap (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) W₀) ≤ (ε + min (√(α(1+ε))) (α + √(3αε))) · dim S`
for every subspace `W₀` of `range pr₀` (including the edge cases `dim S = 0` and `dim (range pr₀) = 0`). -/
theorem isSpread_tight_of_second_moment
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {pr₀ : T →ₗ[ℂ] T}
    (hpr₀ : pr₀.IsSymmetricProjection) (h_comm : ∀ s : Γ, Commute pr₀ (ρ s)) {B : S →ₗ[ℂ] T}
    {ε : ℝ} (hε : 0 ≤ ε) (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε)
    (h_moment : finrank ℂ (range pr₀) * ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) :
    ∀ W₀ : Submodule ℂ (range pr₀),
      let α : ℝ := finrank ℂ W₀ / finrank ℂ (range pr₀)
      ∃ s : Γ, (finrank ℂ (comap (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) W₀) : ℝ) ≤
        (ε + min (Real.sqrt (α * (1 + ε))) (α + Real.sqrt (3 * α * ε))) * finrank ℂ S := by
  intro W₀
  dsimp only
  set n : ℝ := (finrank ℂ S : ℝ)
  set d : ℝ := (finrank ℂ (range pr₀) : ℝ)
  set α : ℝ := (finrank ℂ W₀ : ℝ) / d
  set G : ℝ := (Fintype.card Γ : ℝ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hα : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) hd
  have hG_pos : 0 < G := Nat.cast_pos.2 Fintype.card_pos
  -- Edge case: `d = 0` (`range pr₀` is zero, hence `pr₀ = 0`).
  by_cases hd0 : finrank ℂ (range pr₀) = 0
  · refine ⟨1, ?_⟩
    have hpr₀_zero : pr₀ = 0 := range_eq_bot.1 (Submodule.finrank_eq_zero.1 hd0)
    have hα0 : α = 0 := by simp [α, d, hd0]
    have htop := h_isom ⊤
    have hnorm0 : hilbertSchmidtNorm ((pr₀ ∘ₗ B) ∘ₗ orthoProj (⊤ : Submodule ℂ S)) = 0 := by
      simp [hpr₀_zero, hilbertSchmidtNorm]
    rw [hnorm0, zero_pow two_ne_zero, finrank_top] at htop
    have hle : (finrank ℂ (comap (pr₀.rangeRestrict ∘ₗ ρ 1 ∘ₗ B) W₀) : ℝ) ≤ n :=
      Nat.cast_le.2 (Submodule.finrank_le _)
    rw [hα0]
    simp only [zero_mul, mul_zero, Real.sqrt_zero, add_zero, min_self]
    linarith
  -- Main case: `d > 0`.
  have hd_pos : 0 < d := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0)
  set W : Submodule ℂ T := W₀.map (range pr₀).subtype
  have hW_le : W ≤ range pr₀ := Submodule.map_subtype_le _ W₀
  have h_dimW : (finrank ℂ W : ℝ) = α * d := by
    rw [Submodule.finrank_map_subtype_eq]
    exact (div_mul_cancel₀ _ (ne_of_gt hd_pos)).symm
  -- Define the unprojected and projected sum operators on `T`.
  set S_raw : T →ₗ[ℂ] T := ∑ s : Γ, (ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint
  set B₀ : S →ₗ[ℂ] T := pr₀ ∘ₗ B
  set S₀ : T →ₗ[ℂ] T := ∑ s : Γ, (ρ s ∘ₗ B₀) ∘ₗ (ρ s ∘ₗ B₀).adjoint
  set moment : ℝ := ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2
  -- Norm of `S_raw` via positive-type identity.
  have h_raw_sq : hilbertSchmidtNorm S_raw ^ 2 = G * moment := by
    change ‖hilbertSchmidtVector S_raw‖ ^ 2 = G * moment
    rw [map_sum, norm_sq_eq_re_inner (𝕜 := ℂ),
      inner_sum_sum_eq_card_mul
        (fun s ↦ ((hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 : ℝ) : ℂ))
        (inner_hilbertSchmidtVector_translate hρ B),
      ← ofReal_sum, ← ofReal_natCast, ← ofReal_mul]
    exact ofReal_re _
  have h_raw_le : hilbertSchmidtNorm S_raw ^ 2 ≤ G ^ 2 * (1 + ε) * n ^ 2 / d := by
    rw [le_div_iff₀ hd_pos, h_raw_sq]
    calc G * moment * d
        = G * (d * moment) := by ring
      _ ≤ G * (G * ((1 + ε) * n ^ 2)) := by gcongr
      _ = G ^ 2 * (1 + ε) * n ^ 2 := by ring
  -- `S₀ = pr₀ ∘ₗ S_raw ∘ₗ pr₀`, so `‖S₀‖_HS ≤ ‖S_raw‖_HS`.
  have h_S₀_eq : S₀ = pr₀ ∘ₗ S_raw ∘ₗ pr₀ := by
    ext x
    simp only [S₀, S_raw, comp_apply, LinearMap.sum_apply, map_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    have hcomm_s : pr₀ ∘ₗ ρ s = ρ s ∘ₗ pr₀ := (h_comm s).eq
    have hB₀ : ρ s ∘ₗ B₀ = pr₀ ∘ₗ (ρ s ∘ₗ B) := by
      simp only [B₀, ← comp_assoc, hcomm_s]
    have hterm : (ρ s ∘ₗ B₀) ∘ₗ (ρ s ∘ₗ B₀).adjoint =
        pr₀ ∘ₗ ((ρ s ∘ₗ B) ∘ₗ (ρ s ∘ₗ B).adjoint) ∘ₗ pr₀ := by
      rw [hB₀, adjoint_comp, hpr₀.isSymmetric.adjoint_eq]
      simp only [comp_assoc]
    exact LinearMap.congr_fun hterm x
  have h_S₀_sq_le : hilbertSchmidtNorm S₀ ^ 2 ≤ G ^ 2 * (1 + ε) * n ^ 2 / d := by
    calc hilbertSchmidtNorm S₀ ^ 2
        = hilbertSchmidtNorm (pr₀ ∘ₗ S_raw ∘ₗ pr₀) ^ 2 := by rw [h_S₀_eq]
      _ ≤ hilbertSchmidtNorm S_raw ^ 2 :=
          pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _)
            (hilbertSchmidtNorm_proj_comp_proj_le hpr₀ S_raw) 2
      _ ≤ G ^ 2 * (1 + ε) * n ^ 2 / d := h_raw_le
  -- `orthoProj W ∘ₗ pr₀ = orthoProj W` because `W ≤ range pr₀`.
  have h_projW_pr₀ : orthoProj W ∘ₗ pr₀ = orthoProj W := by
    have h_pr₀_W : pr₀ ∘ₗ orthoProj W = orthoProj W := by
      ext x
      have hx : orthoProj W x ∈ range pr₀ := hW_le (W.starProjection_apply_mem x)
      obtain ⟨y, hy⟩ := hx
      change pr₀ (orthoProj W x) = orthoProj W x
      rw [← hy]
      exact LinearMap.congr_fun hpr₀.isIdempotentElem.eq y
    calc orthoProj W ∘ₗ pr₀
        = (pr₀ ∘ₗ orthoProj W).adjoint := by
          rw [adjoint_comp, hpr₀.isSymmetric.adjoint_eq, adjoint_orthoProj]
      _ = (orthoProj W).adjoint := by rw [h_pr₀_W]
      _ = orthoProj W := adjoint_orthoProj W
  -- Sum identity: `∑ s, ‖orthoProj W ∘ₗ ρ s ∘ₗ B‖² = re ⟪w, v₀⟫`.
  have h_sum_eq_inner_raw :
      ∑ s : Γ, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 =
        re ⟪hilbertSchmidtVector (orthoProj W), hilbertSchmidtVector S_raw⟫_ℂ := by
    simp only [S_raw, map_sum, inner_sum, re_sum, hilbertSchmidtNorm_orthoProj_comp_sq]
  have h_sum_eq_inner_S₀ :
      ∑ s : Γ, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 =
        re ⟪hilbertSchmidtVector (orthoProj W), hilbertSchmidtVector S₀⟫_ℂ := by
    have h_each (s : Γ) : orthoProj W ∘ₗ ρ s ∘ₗ B₀ = orthoProj W ∘ₗ ρ s ∘ₗ B := by
      have hcomm_s : pr₀ ∘ₗ ρ s = ρ s ∘ₗ pr₀ := (h_comm s).eq
      calc orthoProj W ∘ₗ ρ s ∘ₗ B₀
          = orthoProj W ∘ₗ (pr₀ ∘ₗ ρ s) ∘ₗ B := by simp only [B₀, hcomm_s, comp_assoc]
        _ = (orthoProj W ∘ₗ pr₀) ∘ₗ ρ s ∘ₗ B := by simp only [comp_assoc]
        _ = orthoProj W ∘ₗ ρ s ∘ₗ B := by rw [h_projW_pr₀]
    simp only [S₀, map_sum, inner_sum, re_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    rw [← hilbertSchmidtNorm_orthoProj_comp_sq, h_each s]
  -- Bound 1: `∑ s, ‖pr_W ρ(s) B‖² ≤ G · √(α(1+ε)) · n`.
  have h_bound1 : ∑ s : Γ, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      G * Real.sqrt (α * (1 + ε)) * n := by
    have hcs : re ⟪hilbertSchmidtVector (orthoProj W), hilbertSchmidtVector S_raw⟫_ℂ ≤
        hilbertSchmidtNorm (orthoProj W) * hilbertSchmidtNorm S_raw :=
      (re_le_norm _).trans (norm_inner_le_norm _ _)
    rw [h_sum_eq_inner_raw]
    refine hcs.trans ?_
    have hrhs_nonneg : 0 ≤ G * Real.sqrt (α * (1 + ε)) * n := by positivity
    refine (abs_le_of_sq_le_sq' ?_ hrhs_nonneg).2
    have h1 : (hilbertSchmidtNorm (orthoProj W) * hilbertSchmidtNorm S_raw) ^ 2 ≤
        (α * d) * (G ^ 2 * (1 + ε) * n ^ 2 / d) := by
      rw [mul_pow, hilbertSchmidtNorm_orthoProj_sq, h_dimW]
      gcongr
    have h2 : (α * d) * (G ^ 2 * (1 + ε) * n ^ 2 / d) =
        (G * Real.sqrt (α * (1 + ε)) * n) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hd_pos]
    have h3 : (hilbertSchmidtNorm (orthoProj W) * hilbertSchmidtNorm S_raw) ^ 2 ≤
        (G * Real.sqrt (α * (1 + ε)) * n) ^ 2 := h1.trans_eq h2
    exact h3
  -- Bound 2: Scalar-component preservation `∑ s, ‖pr_W ρ(s) B‖² ≤ G · (α + √(3αε)) · n`.
  have h_bound2 : ∑ s : Γ, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      G * (α + Real.sqrt (3 * α * ε)) * n := by
    set c : ℝ := G * n / d
    have hc_nonneg : 0 ≤ c := by positivity
    -- Trace / inner product of `pr₀` with `S₀` is `G * ‖B₀‖_HS² ≥ G * (1 - ε) * n`.
    have h_inner_pr₀_S₀ :
        re ⟪hilbertSchmidtVector pr₀, hilbertSchmidtVector S₀⟫_ℂ =
          G * hilbertSchmidtNorm B₀ ^ 2 := by
      have hterm (s : Γ) :
          re ⟪hilbertSchmidtVector pr₀,
            hilbertSchmidtVector ((ρ s ∘ₗ B₀) ∘ₗ (ρ s ∘ₗ B₀).adjoint)⟫_ℂ =
            hilbertSchmidtNorm B₀ ^ 2 := by
        have hpr₀_comp : pr₀ ∘ₗ (ρ s ∘ₗ B₀) = ρ s ∘ₗ B₀ := by
          have hcomm_s : pr₀ ∘ₗ ρ s = ρ s ∘ₗ pr₀ := (h_comm s).eq
          calc pr₀ ∘ₗ (ρ s ∘ₗ B₀)
              = (pr₀ ∘ₗ ρ s) ∘ₗ (pr₀ ∘ₗ B) := by simp only [B₀, comp_assoc]
            _ = (ρ s ∘ₗ pr₀) ∘ₗ (pr₀ ∘ₗ B) := by rw [hcomm_s]
            _ = ρ s ∘ₗ (pr₀ ∘ₗ pr₀) ∘ₗ B := by simp only [comp_assoc]
            _ = ρ s ∘ₗ B₀ := by
                rw [show pr₀ ∘ₗ pr₀ = pr₀ from hpr₀.isIdempotentElem.eq]
        have h_iso : hilbertSchmidtNorm (ρ s ∘ₗ B₀) = hilbertSchmidtNorm B₀ := by
          have h_unit (y : T) : ‖ρ s y‖ = ‖y‖ := by
            rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hρ, ← norm_eq_sqrt_re_inner]
          refine le_antisymm ?_ ?_
          · exact hilbertSchmidtNorm_le_of_norm_le fun x ↦ by simp [h_unit]
          · exact hilbertSchmidtNorm_le_of_norm_le fun x ↦ by simp [h_unit]
        rw [inner_hilbertSchmidtVector, hpr₀.isSymmetric.adjoint_eq, ← comp_assoc, hpr₀_comp,
          trace_comp_comm', ← hilbertSchmidtNorm_sq_eq_trace, ofReal_re, h_iso]
      simp only [S₀, map_sum, inner_sum, re_sum, hterm, sum_const, card_univ, nsmul_eq_mul, G]
    have h_B₀_ge : (1 - ε) * n ≤ hilbertSchmidtNorm B₀ ^ 2 := by
      have htop := h_isom ⊤
      have h_id : orthoProj (⊤ : Submodule ℂ S) = LinearMap.id := by
        ext x
        exact Submodule.starProjection_eq_self_iff.2 Submodule.mem_top
      rw [h_id, comp_id, finrank_top] at htop
      linarith
    have h_inner_ge : G * (1 - ε) * n ≤
        re ⟪hilbertSchmidtVector pr₀, hilbertSchmidtVector S₀⟫_ℂ := by
      rw [h_inner_pr₀_S₀]
      nlinarith
    -- Compute `‖S₀ - c • pr₀‖_HS² ≤ 3 ε G² n² / d`.
    set v₀ := hilbertSchmidtVector S₀
    set p₀ := hilbertSchmidtVector pr₀
    set w := hilbertSchmidtVector (orthoProj W)
    have hp₀_sq : ‖p₀‖ ^ 2 = d := hilbertSchmidtNorm_isSymmetricProjection_sq hpr₀
    have h_diff_sq : ‖v₀ - (c : ℂ) • p₀‖ ^ 2 ≤ 3 * ε * G ^ 2 * n ^ 2 / d := by
      have hexp : ‖v₀ - (c : ℂ) • p₀‖ ^ 2 =
          ‖v₀‖ ^ 2 - 2 * c * re ⟪p₀, v₀⟫_ℂ + c ^ 2 * ‖p₀‖ ^ 2 := by
        rw [norm_sub_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow,
          sq_abs, inner_smul_right]
        have hre : RCLike.re ((c : ℂ) * ⟪v₀, p₀⟫_ℂ) = c * re ⟪p₀, v₀⟫_ℂ := by
          change re ((c : ℂ) * ⟪v₀, p₀⟫_ℂ) = c * re ⟪p₀, v₀⟫_ℂ
          rw [re_ofReal_mul, ← inner_conj_symm p₀ v₀, conj_re]
        rw [hre]
        ring
      rw [hexp, hp₀_sq]
      have h1 : ‖v₀‖ ^ 2 ≤ G ^ 2 * (1 + ε) * n ^ 2 / d := h_S₀_sq_le
      have h2 : -2 * c * re ⟪p₀, v₀⟫_ℂ ≤ -2 * c * (G * (1 - ε) * n) := by
        nlinarith [h_inner_ge, hc_nonneg]
      have h3 : G ^ 2 * (1 + ε) * n ^ 2 / d - 2 * c * (G * (1 - ε) * n) + c ^ 2 * d =
          3 * ε * G ^ 2 * n ^ 2 / d := by
        simp only [c]
        field_simp [ne_of_gt hd_pos]
        ring
      linarith
    -- Inner product `re ⟪w, p₀⟫ = finrank ℂ W = α * d`.
    have h_inner_w_p₀ : re ⟪w, p₀⟫_ℂ = α * d := by
      rw [inner_hilbertSchmidtVector, adjoint_orthoProj, h_projW_pr₀]
      have h1 : trace ℂ T (orthoProj W) = ((hilbertSchmidtNorm (orthoProj W) ^ 2 : ℝ) : ℂ) := by
        rw [hilbertSchmidtNorm_sq_eq_trace, adjoint_orthoProj, orthoProj_comp_self]
      rw [h1, ofReal_re, hilbertSchmidtNorm_orthoProj_sq, h_dimW]
    -- Split `re ⟪w, v₀⟫ = c * re ⟪w, p₀⟫ + re ⟪w, v₀ - c • p₀⟫`.
    have h_split : re ⟪w, v₀⟫_ℂ = c * (α * d) + re ⟪w, v₀ - (c : ℂ) • p₀⟫_ℂ := by
      have hv : v₀ = (c : ℂ) • p₀ + (v₀ - (c : ℂ) • p₀) := by abel
      conv_lhs => rw [hv]
      rw [inner_add_right, add_re, inner_smul_right, re_ofReal_mul, h_inner_w_p₀]
    have h_cs_rem : re ⟪w, v₀ - (c : ℂ) • p₀⟫_ℂ ≤ G * Real.sqrt (3 * α * ε) * n := by
      have hcs : re ⟪w, v₀ - (c : ℂ) • p₀⟫_ℂ ≤ ‖w‖ * ‖v₀ - (c : ℂ) • p₀‖ :=
        (re_le_norm _).trans (norm_inner_le_norm _ _)
      refine hcs.trans ?_
      have hrhs_nonneg : 0 ≤ G * Real.sqrt (3 * α * ε) * n := by positivity
      refine (abs_le_of_sq_le_sq' ?_ hrhs_nonneg).2
      have hw_sq : ‖w‖ ^ 2 = α * d := by
        change hilbertSchmidtNorm (orthoProj W) ^ 2 = α * d
        rw [hilbertSchmidtNorm_orthoProj_sq, h_dimW]
      have hsq1 : (‖w‖ * ‖v₀ - (c : ℂ) • p₀‖) ^ 2 ≤
          (α * d) * (3 * ε * G ^ 2 * n ^ 2 / d) := by
        rw [mul_pow, hw_sq]
        gcongr
      have hsq2 : (α * d) * (3 * ε * G ^ 2 * n ^ 2 / d) =
          (G * Real.sqrt (3 * α * ε) * n) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [ne_of_gt hd_pos]
      have hsq3 : (‖w‖ * ‖v₀ - (c : ℂ) • p₀‖) ^ 2 ≤ (G * Real.sqrt (3 * α * ε) * n) ^ 2 :=
        hsq1.trans_eq hsq2
      exact hsq3
    have hc_main : c * (α * d) = G * α * n := by
      simp only [c]
      field_simp [ne_of_gt hd_pos]
    rw [h_sum_eq_inner_S₀]
    linarith [h_split, h_cs_rem, hc_main]
  -- Combine both bounds into `min` and pick an achieving `s : Γ`.
  have h_sum_min : ∑ s : Γ, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      G * (min (Real.sqrt (α * (1 + ε))) (α + Real.sqrt (3 * α * ε)) * n) := by
    have h1 : ∑ s : Γ, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
        G * (Real.sqrt (α * (1 + ε)) * n) := by linarith [h_bound1]
    have h2 : ∑ s : Γ, hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
        G * ((α + Real.sqrt (3 * α * ε)) * n) := by linarith [h_bound2]
    rcases le_total (Real.sqrt (α * (1 + ε))) (α + Real.sqrt (3 * α * ε)) with hle | hle
    · rw [min_eq_left hle]; exact h1
    · rw [min_eq_right hle]; exact h2
  obtain ⟨s, -, hs⟩ : ∃ s ∈ (Finset.univ : Finset Γ),
      hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
        min (Real.sqrt (α * (1 + ε))) (α + Real.sqrt (3 * α * ε)) * n :=
    exists_le_of_sum_le univ_nonempty (by rwa [sum_const, card_univ, nsmul_eq_mul])
  refine ⟨s, ?_⟩
  set W' : Submodule ℂ S := W₀.comap (pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B)
  have h_agree (x : S) (hx : x ∈ W') : ρ s (pr₀ (B x)) = orthoProj W (ρ s (B x)) := by
    have h_mem : pr₀ (ρ s (B x)) ∈ W :=
      Submodule.mem_map_of_mem (f := (range pr₀).subtype) hx
    have h_orth (w : T) (hw : w ∈ W) : ⟪ρ s (B x) - pr₀ (ρ s (B x)), w⟫_ℂ = 0 := by
      obtain ⟨y, rfl⟩ : w ∈ range pr₀ := hW_le hw
      simp [← hpr₀.isSymmetric _ y, ← mul_apply_eq_comp pr₀ pr₀, hpr₀.isIdempotentElem.eq]
    rw [← mul_apply_eq_comp, ← (h_comm s).eq, mul_apply_eq_comp]
    exact (Submodule.eq_starProjection_of_mem_of_inner_eq_zero h_mem h_orth).symm
  have h_preimage : hilbertSchmidtNorm ((pr₀ ∘ₗ B) ∘ₗ orthoProj W') ≤
      hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) := by
    refine (hilbertSchmidtNorm_le_of_norm_le fun x ↦ ?_).trans
      (hilbertSchmidtNorm_comp_orthoProj_le _ W')
    have h_isometry (y : T) : ‖ρ s y‖ = ‖y‖ := by
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), hρ, ← norm_eq_sqrt_re_inner]
    calc ‖pr₀ (B (orthoProj W' x))‖
        = ‖ρ s (pr₀ (B (orthoProj W' x)))‖ := (h_isometry _).symm
      _ ≤ ‖orthoProj W (ρ s (B (orthoProj W' x)))‖ := by
          rw [h_agree (orthoProj W' x) (W'.starProjection_apply_mem x)]
  have h_near : (finrank ℂ W' : ℝ) - ε * n ≤
      hilbertSchmidtNorm ((pr₀ ∘ₗ B) ∘ₗ orthoProj W') ^ 2 := h_isom W'
  have h_sq_le : hilbertSchmidtNorm ((pr₀ ∘ₗ B) ∘ₗ orthoProj W') ^ 2 ≤
      hilbertSchmidtNorm (orthoProj W ∘ₗ ρ s ∘ₗ B) ^ 2 :=
    pow_le_pow_left₀ (hilbertSchmidtNorm_nonneg _) h_preimage 2
  linarith

/-- **Exact drop-in replacement for `New.isSpread_of_second_moment`.**
Follows immediately from `isSpread_tight_of_second_moment` by AM-GM
`√(α(1+ε)) ≤ (1 + α + ε) / 2`. -/
theorem isSpread_of_second_moment
    (hρ : ∀ (s : Γ) (x y : T), ⟪ρ s x, ρ s y⟫_ℂ = ⟪x, y⟫_ℂ) {pr₀ : T →ₗ[ℂ] T}
    (hpr₀ : pr₀.IsSymmetricProjection) (h_comm : ∀ s : Γ, Commute pr₀ (ρ s)) {B : S →ₗ[ℂ] T}
    {ε : ℝ} (hε : 0 ≤ ε) (h_isom : IsNearIsometry (pr₀ ∘ₗ B) ε)
    (h_moment : finrank ℂ (range pr₀) * ∑ s : Γ, hilbertSchmidtNorm (B.adjoint ∘ₗ ρ s ∘ₗ B) ^ 2 ≤
      Fintype.card Γ * ((1 + ε) * finrank ℂ S ^ 2)) :
    IsSpread (fun s : Γ ↦ pr₀.rangeRestrict ∘ₗ ρ s ∘ₗ B) (3 / 2 * ε) := by
  intro W₀
  dsimp only
  set α : ℝ := finrank ℂ W₀ / finrank ℂ (range pr₀)
  have hα : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  obtain ⟨s, hs⟩ := isSpread_tight_of_second_moment hρ hpr₀ h_comm hε h_isom h_moment W₀
  refine ⟨s, hs.trans ?_⟩
  have h_amgm : Real.sqrt (α * (1 + ε)) ≤ (1 + α + ε) / 2 := by
    refine Real.sqrt_le_iff.2 ⟨by linarith, ?_⟩
    nlinarith [sq_nonneg (α - (1 + ε))]
  have h_min : min (Real.sqrt (α * (1 + ε))) (α + Real.sqrt (3 * α * ε)) ≤ (1 + α + ε) / 2 :=
    (min_le_left _ _).trans h_amgm
  have h_coeff : ε + min (Real.sqrt (α * (1 + ε))) (α + Real.sqrt (3 * α * ε)) ≤
      (1 + α) / 2 + 3 / 2 * ε := by linarith
  exact mul_le_mul_of_nonneg_right h_coeff (Nat.cast_nonneg _)

/-- **Sharpness witness (`B = id`, `pr₀ = id`, `Γ = PUnit`, `ε = 0`).**
When `dim S > 0`, the tightened bound at `ε = 0` achieves exact equality
`dim W₀ = (0 + min √α α) · dim S` for every subspace `W₀` of `S`. -/
theorem isSpread_tight_eq_at_id [Nontrivial S] (W₀ : Submodule ℂ S) :
    let α : ℝ := finrank ℂ W₀ / finrank ℂ S
    (0 + min (Real.sqrt (α * (1 + 0))) (α + Real.sqrt (3 * α * 0))) * finrank ℂ S =
      finrank ℂ W₀ := by
  dsimp only
  set α : ℝ := finrank ℂ W₀ / finrank ℂ S
  have hS_pos : (0 : ℝ) < finrank ℂ S := Nat.cast_pos.2 Module.finrank_pos
  have hα0 : 0 ≤ α := div_nonneg (Nat.cast_nonneg _) (le_of_lt hS_pos)
  have hα1 : α ≤ 1 := by
    rw [div_le_one hS_pos]
    exact_mod_cast Submodule.finrank_le W₀
  have h_le_sqrt : α ≤ Real.sqrt α :=
    calc α = Real.sqrt (α ^ 2) := (Real.sqrt_sq hα0).symm
      _ ≤ Real.sqrt α := Real.sqrt_le_sqrt (by nlinarith)
  simp only [add_zero, mul_one, mul_zero, Real.sqrt_zero, zero_add]
  rw [min_eq_right h_le_sqrt]
  exact div_mul_cancel₀ _ (ne_of_gt hS_pos)

end MainTheorems

end FewTranslatesBypass

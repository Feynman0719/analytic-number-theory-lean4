import Mathlib

/-!
# Character-free proof of `card_mul_sum_det_eq_zero_le` via subspace intersection

This module gives a self-contained, additive-character-free and Fourier-free proof of
`New.card_mul_sum_det_eq_zero_le` (originally proved in
`grh/src/New/Spanning/SecondMoment/PositiveType.lean` using primitive additive characters and
finite Fourier orthogonality).

Instead of `AddChar` / `FiniteFourier` / `TensorProduct` / `EuclideanSpace`, we use:
1. Pure finite-sum Cauchy–Schwarz in `H` for the positive-type kernel `Θ (a⁻¹ * b) = ⟪u a, u b⟫_ℂ`;
2. Exact orthogonal-complement subspace intersection `W₁⊥ ∩ π(s)⁻¹ W₁⊥ = (W₁ + π(s)ᵀ W₁)⊥` over `kⁿ`.
-/

open scoped BigOperators
open InnerProductSpace Finset Complex Matrix Fintype

namespace PositiveTypeBypass

/-- Inverse-transpose automorphism `g ↦ (gᵀ)⁻¹` on `GL n R`, matching `New.invTransposeGL`. -/
def invTransposeGL {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R] :
    GL n R ≃* GL n R where
  toFun g :=
    { val := (g⁻¹ : GL n R).valᵀ
      inv := g.valᵀ
      val_inv := by rw [← transpose_mul, Units.mul_inv, transpose_one]
      inv_val := by rw [← transpose_mul, Units.inv_mul, transpose_one] }
  invFun g :=
    { val := (g⁻¹ : GL n R).valᵀ
      inv := g.valᵀ
      val_inv := by rw [← transpose_mul, Units.mul_inv, transpose_one]
      inv_val := by rw [← transpose_mul, Units.inv_mul, transpose_one] }
  left_inv g := by ext1; simp
  right_inv g := by ext1; simp
  map_mul' g₁ g₂ := by
    ext1
    change ((g₁ * g₂)⁻¹ : GL n R).valᵀ = (g₁⁻¹ : GL n R).valᵀ * (g₂⁻¹ : GL n R).valᵀ
    rw [_root_.mul_inv_rev, Units.val_mul, transpose_mul]

section PositiveTypeHelpers

variable {G H : Type*} [Group G] [Fintype G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Bilinear form of a positive-type kernel `Θ (a⁻¹ * b) = ⟪u a, u b⟫_ℂ` on real functions
`f, g : X → ℝ` under a group action `ρ : G →* (X ≃ X)`. -/
private lemma inner_sum_act_eq_card_mul {X : Type*} [Fintype X]
    {u : G → H} {Θ : G → ℝ} (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b))
    (ρ : G →* Equiv.Perm X) (f₀ f₁ : X → ℝ) :
    ∑ z : X, (⟪∑ b : G, (f₁ (ρ b⁻¹ z) : ℂ) • u b,
        ∑ a : G, (f₀ (ρ a⁻¹ z) : ℂ) • u a⟫_ℂ).re =
      (Fintype.card G : ℝ) * ∑ s : G, Θ s * ∑ x : X, f₀ x * f₁ (ρ s x) := by
  have h_re_inner (b a : G) (z : X) :
      (⟪(f₁ (ρ b⁻¹ z) : ℂ) • u b, (f₀ (ρ a⁻¹ z) : ℂ) • u a⟫_ℂ).re =
        f₁ (ρ b⁻¹ z) * f₀ (ρ a⁻¹ z) * Θ (b⁻¹ * a) := by
    rw [inner_smul_left, inner_smul_right, hu b a]
    simp [mul_left_comm, mul_comm]
  have h_z (z : X) :
      (⟪∑ b : G, (f₁ (ρ b⁻¹ z) : ℂ) • u b, ∑ a : G, (f₀ (ρ a⁻¹ z) : ℂ) • u a⟫_ℂ).re =
        ∑ b : G, ∑ a : G, f₁ (ρ b⁻¹ z) * f₀ (ρ a⁻¹ z) * Θ (b⁻¹ * a) := by
    rw [sum_inner]
    simp only [inner_sum, Complex.re_sum, h_re_inner]
  simp_rw [h_z]
  rw [Finset.sum_comm]
  trans ∑ b : G, ∑ a : G, Θ (b⁻¹ * a) * ∑ z : X, f₀ (ρ a⁻¹ z) * f₁ (ρ b⁻¹ z)
  · apply Finset.sum_congr rfl; intro b _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro z _
    ring
  have h_inner_sum (b a : G) :
      ∑ z : X, f₀ (ρ a⁻¹ z) * f₁ (ρ b⁻¹ z) = ∑ x : X, f₀ x * f₁ (ρ (b⁻¹ * a) x) := by
    symm
    refine Fintype.sum_equiv (ρ a) _ _ fun x ↦ ?_
    have h1 : ρ a⁻¹ (ρ a x) = x := by
      rw [← Equiv.Perm.mul_apply, ← map_mul, inv_mul_cancel, map_one, Equiv.Perm.one_apply]
    have h2 : ρ b⁻¹ (ρ a x) = ρ (b⁻¹ * a) x := by
      rw [← Equiv.Perm.mul_apply, ← map_mul]
    rw [h1, h2]
  simp_rw [h_inner_sum]
  have h_row (b : G) :
      ∑ a : G, Θ (b⁻¹ * a) * ∑ x : X, f₀ x * f₁ (ρ (b⁻¹ * a) x) =
        ∑ s : G, Θ s * ∑ x : X, f₀ x * f₁ (ρ s x) :=
    (Group.mulLeft_bijective b⁻¹).sum_comp fun s ↦ Θ s * ∑ x : X, f₀ x * f₁ (ρ s x)
  simp_rw [h_row]
  simp

/-- Cauchy–Schwarz for the positive-type bilinear form on `X → ℝ`. -/
private lemma bilinear_le_sqrt_mul_sqrt {X : Type*} [Fintype X]
    {u : G → H} {Θ : G → ℝ} (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b))
    (ρ : G →* Equiv.Perm X) (f₀ f₁ : X → ℝ) :
    ∑ s : G, Θ s * ∑ x : X, f₀ x * f₁ (ρ s x) ≤
      √(∑ s : G, Θ s * ∑ x : X, f₁ x * f₁ (ρ s x)) *
      √(∑ s : G, Θ s * ∑ x : X, f₀ x * f₀ (ρ s x)) := by
  let F₀ (z : X) : H := ∑ a : G, (f₀ (ρ a⁻¹ z) : ℂ) • u a
  let F₁ (z : X) : H := ∑ b : G, (f₁ (ρ b⁻¹ z) : ℂ) • u b
  have h_eq01 : ∑ z : X, (⟪F₁ z, F₀ z⟫_ℂ).re =
      (Fintype.card G : ℝ) * ∑ s : G, Θ s * ∑ x : X, f₀ x * f₁ (ρ s x) :=
    inner_sum_act_eq_card_mul hu ρ f₀ f₁
  have h_eq00 : ∑ z : X, ‖F₀ z‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ s : G, Θ s * ∑ x : X, f₀ x * f₀ (ρ s x) := by
    have := inner_sum_act_eq_card_mul hu ρ f₀ f₀
    simpa [F₀, norm_sq_eq_re_inner (𝕜 := ℂ)] using this
  have h_eq11 : ∑ z : X, ‖F₁ z‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ s : G, Θ s * ∑ x : X, f₁ x * f₁ (ρ s x) := by
    have := inner_sum_act_eq_card_mul hu ρ f₁ f₁
    simpa [F₁, norm_sq_eq_re_inner (𝕜 := ℂ)] using this
  have h_cs : ∑ z : X, (⟪F₁ z, F₀ z⟫_ℂ).re ≤
      √(∑ z : X, ‖F₁ z‖ ^ 2) * √(∑ z : X, ‖F₀ z‖ ^ 2) := by
    calc ∑ z : X, (⟪F₁ z, F₀ z⟫_ℂ).re
        ≤ ∑ z : X, ‖F₁ z‖ * ‖F₀ z‖ :=
          Finset.sum_le_sum fun z _ ↦ re_inner_le_norm (𝕜 := ℂ) (F₁ z) (F₀ z)
      _ ≤ √(∑ z : X, ‖F₁ z‖ ^ 2) * √(∑ z : X, ‖F₀ z‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun z ↦ ‖F₁ z‖) (fun z ↦ ‖F₀ z‖)
  rw [h_eq01, h_eq00, h_eq11] at h_cs
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have h0_nn : 0 ≤ ∑ s : G, Θ s * ∑ x : X, f₀ x * f₀ (ρ s x) := by
    have : 0 ≤ (Fintype.card G : ℝ) * ∑ s : G, Θ s * ∑ x : X, f₀ x * f₀ (ρ s x) := by
      rw [← h_eq00]; exact Finset.sum_nonneg fun z _ ↦ sq_nonneg _
    exact nonneg_of_mul_nonneg_right this hG_pos
  have h1_nn : 0 ≤ ∑ s : G, Θ s * ∑ x : X, f₁ x * f₁ (ρ s x) := by
    have : 0 ≤ (Fintype.card G : ℝ) * ∑ s : G, Θ s * ∑ x : X, f₁ x * f₁ (ρ s x) := by
      rw [← h_eq11]; exact Finset.sum_nonneg fun z _ ↦ sq_nonneg _
    exact nonneg_of_mul_nonneg_right this hG_pos
  rw [Real.sqrt_mul hG_pos.le, Real.sqrt_mul hG_pos.le] at h_cs
  have h_rhs :
      √(Fintype.card G : ℝ) * √(∑ s : G, Θ s * ∑ x : X, f₁ x * f₁ (ρ s x)) *
      (√(Fintype.card G : ℝ) * √(∑ s : G, Θ s * ∑ x : X, f₀ x * f₀ (ρ s x))) =
      (Fintype.card G : ℝ) *
      (√(∑ s : G, Θ s * ∑ x : X, f₁ x * f₁ (ρ s x)) *
       √(∑ s : G, Θ s * ∑ x : X, f₀ x * f₀ (ρ s x))) := by
    have hsq : √(Fintype.card G : ℝ) * √(Fintype.card G : ℝ) = Fintype.card G :=
      Real.mul_self_sqrt hG_pos.le
    calc √(Fintype.card G : ℝ) * √(∑ s : G, Θ s * ∑ x : X, f₁ x * f₁ (ρ s x)) *
          (√(Fintype.card G : ℝ) * √(∑ s : G, Θ s * ∑ x : X, f₀ x * f₀ (ρ s x)))
        = (√(Fintype.card G : ℝ) * √(Fintype.card G : ℝ)) *
          (√(∑ s : G, Θ s * ∑ x : X, f₁ x * f₁ (ρ s x)) *
           √(∑ s : G, Θ s * ∑ x : X, f₀ x * f₀ (ρ s x))) := by ring
      _ = (Fintype.card G : ℝ) *
          (√(∑ s : G, Θ s * ∑ x : X, f₁ x * f₁ (ρ s x)) *
           √(∑ s : G, Θ s * ∑ x : X, f₀ x * f₀ (ρ s x))) := by rw [hsq]
  rw [h_rhs] at h_cs
  exact le_of_mul_le_mul_left h_cs hG_pos

/-- Transport mass `Θ {s | ρ s x = y}` is at most the geometric mean of the two stabiliser masses. -/
private lemma sum_transport_le_sqrt_mul_sqrt {X : Type*} [Fintype X] [DecidableEq X]
    {u : G → H} {Θ : G → ℝ} (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b))
    (ρ : G →* Equiv.Perm X) (x y : X) :
    ∑ s : G with ρ s x = y, Θ s ≤
      √(∑ s : G with ρ s y = y, Θ s) * √(∑ s : G with ρ s x = x, Θ s) := by
  have h := bilinear_le_sqrt_mul_sqrt hu ρ
    (fun z ↦ if z = x then (1 : ℝ) else 0)
    (fun z ↦ if z = y then (1 : ℝ) else 0)
  have h_eval (a b : X) :
      ∑ s : G, Θ s * ∑ z : X, (if z = a then (1 : ℝ) else 0) * (if ρ s z = b then 1 else 0) =
        ∑ s : G with ρ s a = b, Θ s := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl; intro s _
    have h_in :
        ∑ z : X, (if z = a then (1 : ℝ) else 0) * (if ρ s z = b then 1 else 0) =
          if ρ s a = b then 1 else 0 := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro z _ hz; simp [hz]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [h_in]
    simp [mul_ite]
  simpa only [h_eval] using h

end PositiveTypeHelpers

section MainTheorem

variable {G H k n m : Type*} [Group G] [Fintype G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [Field k] [Fintype k] [DecidableEq k] [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  {u : G → H}

/-- Action of `GL n k` on `n → k` as a permutation group homomorphism. -/
private def glToPerm (π : G →* GL n k) : G →* Equiv.Perm (n → k) where
  toFun s :=
    { toFun := fun x ↦ π s • x
      invFun := fun x ↦ (π s)⁻¹ • x
      left_inv := fun x ↦ by simp [← mul_smul]
      right_inv := fun x ↦ by simp [← mul_smul] }
  map_one' := by ext x; simp
  map_mul' a b := by ext x; simp [mul_smul]

/-- The right kernel of a singular matrix over a finite field `k` has at least `|k|` elements. -/
private lemma card_le_card_filter_mulVec_eq_zero {Z : Matrix m m k} (hZ : Z.det = 0) :
    Fintype.card k ≤ #{v : m → k | Z *ᵥ v = 0} := by
  obtain ⟨v, hv, hvZ⟩ : ∃ v : m → k, v ≠ 0 ∧ Z *ᵥ v = 0 := exists_mulVec_eq_zero_iff.2 hZ
  exact card_le_card_of_injOn (fun t : k ↦ t • v) (by simp [mulVec_smul, hvZ])
    (smul_left_injective k hv).injOn

/-- Exact cardinality of the orthogonal intersection `W₁⊥ ∩ π(s)⁻¹ W₁⊥` in terms of
`|W₁ ∩ π(s)ᵀ W₁|` when `A₁ : Matrix n m k` has linearly independent columns. -/
private lemma card_orth_inter_eq (A₁ : Matrix n m k)
    (hA₁ : Function.Injective fun v : m → k ↦ A₁ *ᵥ v) (g : GL n k) :
    (#{y : n → k | A₁ᵀ *ᵥ y = 0 ∧ A₁ᵀ *ᵥ (g • y) = 0} : ℝ) *
      (Fintype.card k : ℝ) ^ (2 * Fintype.card m) =
      (Fintype.card k : ℝ) ^ Fintype.card n *
        (#{p : (m → k) × (m → k) | invTransposeGL g • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} : ℝ) := by
  classical
  -- Define subspaces `W₁ = range (mulVecLin A₁)` and `W₂ = range (mulVecLin (g.valᵀ * A₁))`.
  let W₁ : Submodule k (n → k) := LinearMap.range A₁.mulVecLin
  let W₂ : Submodule k (n → k) := LinearMap.range (g.valᵀ * A₁).mulVecLin
  let K : Submodule k (n → k) :=
    LinearMap.ker A₁ᵀ.mulVecLin ⊓ LinearMap.ker (A₁ᵀ * g.val).mulVecLin
  -- 1. `K` is the exact kernel of the stacked linear map `y ↦ (A₁ᵀ y, A₁ᵀ g y)`.
  have hK_card : #{y : n → k | A₁ᵀ *ᵥ y = 0 ∧ A₁ᵀ *ᵥ (g • y) = 0} = Fintype.card K := by
    rw [Fintype.card_subtype]
    congr 1; ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, K, Submodule.mem_inf,
      LinearMap.mem_ker, Matrix.mulVecLin_apply]
    change A₁ᵀ *ᵥ y = 0 ∧ A₁ᵀ *ᵥ (g.val *ᵥ y) = 0 ↔ A₁ᵀ *ᵥ y = 0 ∧ (A₁ᵀ * g.val) *ᵥ y = 0
    rw [mulVec_mulVec]
  -- 2. The dual pairing identifies `finrank K + finrank (W₁ ⊔ W₂) = card n`.
  let B : Matrix (m ⊕ m) n k := Matrix.of fun i j ↦
    Sum.elim (fun r ↦ A₁ᵀ r j) (fun r ↦ (A₁ᵀ * g.val) r j) i
  have hker_B : LinearMap.ker B.mulVecLin = K := by
    ext y
    simp only [LinearMap.mem_ker, Submodule.mem_inf, Matrix.mulVecLin_apply, K]
    constructor
    · intro h
      constructor
      · ext r; have := congr_fun h (Sum.inl r); simpa [B, mulVec, dotProduct] using this
      · ext r; have := congr_fun h (Sum.inr r); simpa [B, mulVec, dotProduct] using this
    · rintro ⟨h1, h2⟩
      ext (r | r)
      · have := congr_fun h1 r; simpa [B, mulVec, dotProduct] using this
      · have := congr_fun h2 r; simpa [B, mulVec, dotProduct] using this
  have hBT_mulVec (v : m ⊕ m → k) :
      Bᵀ *ᵥ v = A₁ *ᵥ (v ∘ Sum.inl) + (g.valᵀ * A₁) *ᵥ (v ∘ Sum.inr) := by
    ext j
    simp only [mulVec, dotProduct, Pi.add_apply, Fintype.sum_sum_type, transpose_apply, B,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    congr 1
    apply Finset.sum_congr rfl; intro r _
    have h_entry : (A₁ᵀ * g.val) r j = (g.valᵀ * A₁) j r := by
      calc (A₁ᵀ * g.val) r j = (A₁ᵀ * g.val)ᵀ j r := rfl
        _ = (g.valᵀ * A₁) j r := by rw [transpose_mul, transpose_transpose]
    rw [h_entry]
  have hrange_BT : LinearMap.range Bᵀ.mulVecLin = W₁ ⊔ W₂ := by
    ext x
    simp only [LinearMap.mem_range, Submodule.mem_sup, Matrix.mulVecLin_apply, W₁, W₂]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨A₁ *ᵥ (v ∘ Sum.inl), ⟨v ∘ Sum.inl, rfl⟩,
        (g.valᵀ * A₁) *ᵥ (v ∘ Sum.inr), ⟨v ∘ Sum.inr, rfl⟩, (hBT_mulVec v).symm⟩
    · rintro ⟨_, ⟨v₁, rfl⟩, _, ⟨v₂, rfl⟩, rfl⟩
      exact ⟨Sum.elim v₁ v₂, by simpa using hBT_mulVec (Sum.elim v₁ v₂)⟩
  have h_rank_nullity :
      Module.finrank k K + Module.finrank k (W₁ ⊔ W₂ : Submodule k (n → k)) = Fintype.card n := by
    have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    rw [Module.finrank_pi, hker_B] at h1
    have h2 : Module.finrank k (LinearMap.range B.mulVecLin) =
        Module.finrank k (LinearMap.range Bᵀ.mulVecLin) := by
      simpa [Matrix.rank] using (Matrix.rank_transpose B).symm
    rw [h2, hrange_BT, add_comm] at h1
    exact h1
  -- 3. `finrank W₁ = card m` and `finrank W₂ = card m` by injectivity of `A₁`.
  have hW₁_dim : Module.finrank k W₁ = Fintype.card m := by
    have hker : LinearMap.ker A₁.mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.2 hA₁
    have h := LinearMap.finrank_range_add_finrank_ker A₁.mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi] at h
    exact h
  have hA₂_inj : Function.Injective fun v : m → k ↦ (g.valᵀ * A₁) *ᵥ v := by
    intro v₁ v₂ h
    apply hA₁
    have h' : (g⁻¹ : GL n k).valᵀ *ᵥ ((g.valᵀ * A₁) *ᵥ v₁) =
        (g⁻¹ : GL n k).valᵀ *ᵥ ((g.valᵀ * A₁) *ᵥ v₂) := congrArg _ h
    rw [mulVec_mulVec, mulVec_mulVec, ← Matrix.mul_assoc, ← transpose_mul, Units.mul_inv,
      transpose_one, Matrix.one_mul] at h'
    exact h'
  have hW₂_dim : Module.finrank k W₂ = Fintype.card m := by
    have hker : LinearMap.ker (g.valᵀ * A₁).mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.2 hA₂_inj
    have h := LinearMap.finrank_range_add_finrank_ker (g.valᵀ * A₁).mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi] at h
    exact h
  have h_sup_inf : Module.finrank k (W₁ ⊔ W₂ : Submodule k (n → k)) +
      Module.finrank k (W₁ ⊓ W₂ : Submodule k (n → k)) = 2 * Fintype.card m := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq W₁ W₂
    omega
  -- 4. Identify `W₁ ⊓ W₂` with `{p : (m → k) × (m → k) | invTransposeGL g • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2}`.
  have h_inf_card :
      #{p : (m → k) × (m → k) | invTransposeGL g • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} =
        Fintype.card (W₁ ⊓ W₂ : Submodule k (n → k)) := by
    rw [Fintype.card_subtype]
    refine Finset.card_bij (fun p _ ↦ A₁ *ᵥ p.1) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      refine ⟨⟨p.1, rfl⟩, ⟨p.2, ?_⟩⟩
      change (g.valᵀ * A₁) *ᵥ p.2 = A₁ *ᵥ p.1
      have h' : g.valᵀ *ᵥ (invTransposeGL g • (A₁ *ᵥ p.1)) = g.valᵀ *ᵥ (A₁ *ᵥ p.2) :=
        congrArg _ hp
      change g.valᵀ *ᵥ ((g⁻¹ : GL n k).valᵀ *ᵥ (A₁ *ᵥ p.1)) = g.valᵀ *ᵥ (A₁ *ᵥ p.2) at h'
      rw [mulVec_mulVec, mulVec_mulVec, ← transpose_mul, Units.inv_mul,
        transpose_one, Matrix.one_mul] at h'
      rw [← mulVec_mulVec]
      exact h'.symm
    · intro p₁ hp₁ p₂ hp₂ h1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have hfst : p₁.1 = p₂.1 := hA₁ h1
      have hsnd : p₁.2 = p₂.2 := hA₁ (by dsimp only; rw [← hp₁, ← hp₂, hfst])
      exact Prod.ext hfst hsnd
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Submodule.mem_inf] at hx
      rcases hx with ⟨⟨v₁, hv₁⟩, ⟨v₂, hv₂⟩⟩
      change A₁ *ᵥ v₁ = x at hv₁
      change (g.valᵀ * A₁) *ᵥ v₂ = x at hv₂
      refine ⟨(v₁, v₂), ?_, hv₁⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change (g⁻¹ : GL n k).valᵀ *ᵥ (A₁ *ᵥ v₁) = A₁ *ᵥ v₂
      rw [hv₁, ← hv₂, mulVec_mulVec, ← Matrix.mul_assoc, ← transpose_mul, Units.mul_inv,
        transpose_one, Matrix.one_mul]
  -- 5. Combine dimensions into cardinalities via `Module.card_eq_pow_finrank`.
  have hK_pow : Fintype.card K = Fintype.card k ^ Module.finrank k K := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := k) (V := K)]
  have hInf_pow : Fintype.card (W₁ ⊓ W₂ : Submodule k (n → k)) =
      Fintype.card k ^ Module.finrank k (W₁ ⊓ W₂ : Submodule k (n → k)) := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := k) (V := (W₁ ⊓ W₂ : Submodule k (n → k)))]
  rw [hK_card, h_inf_card, hK_pow, hInf_pow]
  norm_cast
  rw [← pow_add, ← pow_add]
  congr 1
  omega

/-- **Character-free drop-in replacement for `New.card_mul_sum_det_eq_zero_le`.**
Proves the exact same bound without primitive additive characters or finite Fourier analysis. -/
theorem card_mul_sum_det_eq_zero_le (π : G →* GL n k)
    (A₀ A₁ : Matrix n m k) {Θ : G → ℝ} (hΘ : ∀ s : G, 0 ≤ Θ s)
    (hu : ∀ a b : G, ⟪u a, u b⟫_ℂ = Θ (a⁻¹ * b)) (Y : ℝ) (hY : 0 ≤ Y)
    (h_fix₀ : ∀ v : m → k, v ≠ 0 → ∑ s : G with A₀ *ᵥ v = π s • A₀ *ᵥ v, Θ s ≤ Y)
    (h_fix₁ : ∀ v : m → k, v ≠ 0 →
      ∑ s : G with A₁ *ᵥ v = invTransposeGL (π s) • A₁ *ᵥ v, Θ s ≤ Y) :
    Fintype.card k * ∑ s : G with (A₁ᵀ * (π s).val * A₀).det = 0, Θ s ≤
      2 * ∑ s : G, Θ s +
        Fintype.card k ^ Fintype.card m * √(Fintype.card k ^ Fintype.card n) * Y := by
  set q : ℝ := (Fintype.card k : ℝ)
  set Q : ℝ := q ^ Fintype.card m
  have hq_pos : 0 < q := Nat.cast_pos.2 Fintype.card_pos
  have hq_ge1 : (1 : ℝ) ≤ q := Nat.one_le_cast.2 Fintype.card_pos
  have hQ_pos : 0 < Q := pow_pos hq_pos _
  have h_tot_nn : 0 ≤ ∑ s : G, Θ s := Finset.sum_nonneg fun s _ ↦ hΘ s
  have h_sqrt_ge1 : 1 ≤ √(q ^ Fintype.card n) := by
    rw [Real.one_le_sqrt]
    exact one_le_pow₀ hq_ge1
  -- Case 0: `m` is empty (`0 × 0` determinant is `1 ≠ 0`).
  by_cases hm : Fintype.card m = 0
  · have : IsEmpty m := Fintype.card_eq_zero_iff.1 hm
    have h_empty : ∑ s : G with (A₁ᵀ * (π s).val * A₀).det = 0, Θ s = 0 := by
      apply Finset.sum_eq_zero; intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.det_isEmpty] at hs
      exact absurd hs one_ne_zero
    rw [h_empty, mul_zero]
    positivity
  have hm_pos : 1 ≤ Fintype.card m := Nat.one_le_iff_ne_zero.2 hm
  have hq_le_Q : q ≤ Q := by
    simpa [Q] using pow_le_pow_right₀ hq_ge1 hm_pos
  -- Case 1: `A₀` or `A₁` has a nonzero kernel vector; then `∑ Θ ≤ Y` directly.
  by_cases h_inj : (Function.Injective fun v : m → k ↦ A₀ *ᵥ v) ∧
      (Function.Injective fun v : m → k ↦ A₁ *ᵥ v)
  swap
  · have h_tot_le_Y : ∑ s : G, Θ s ≤ Y := by
      by_cases h0 : Function.Injective fun v : m → k ↦ A₀ *ᵥ v
      · have h1 : ¬ Function.Injective fun v : m → k ↦ A₁ *ᵥ v := fun h ↦ h_inj ⟨h0, h⟩
        have hker : LinearMap.ker A₁.mulVecLin ≠ ⊥ := mt LinearMap.ker_eq_bot.1 h1
        obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
        have hv0 : A₁ *ᵥ v = 0 := hv_mem
        simpa [hv0] using h_fix₁ v hv_ne
      · have hker : LinearMap.ker A₀.mulVecLin ≠ ⊥ := mt LinearMap.ker_eq_bot.1 h0
        obtain ⟨v, hv_mem, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
        have hv0 : A₀ *ᵥ v = 0 := hv_mem
        simpa [hv0] using h_fix₀ v hv_ne
    have h_sub_le : ∑ s : G with (A₁ᵀ * (π s).val * A₀).det = 0, Θ s ≤ ∑ s : G, Θ s :=
      Finset.sum_le_univ_sum_of_nonneg hΘ
    have h1 : q * ∑ s : G with (A₁ᵀ * (π s).val * A₀).det = 0, Θ s ≤ q * Y :=
      mul_le_mul_of_nonneg_left (h_sub_le.trans h_tot_le_Y) hq_pos.le
    have h2 : q * Y ≤ Q * √(q ^ Fintype.card n) * Y := by
      have : q ≤ Q * √(q ^ Fintype.card n) :=
        calc q ≤ Q := hq_le_Q
          _ = Q * 1 := (mul_one Q).symm
          _ ≤ Q * √(q ^ Fintype.card n) := mul_le_mul_of_nonneg_left h_sqrt_ge1 hQ_pos.le
      exact mul_le_mul_of_nonneg_right this hY
    linarith
  -- Case 2: Both `A₀` and `A₁` are injective. Run the subspace-intersection Cauchy–Schwarz proof.
  rcases h_inj with ⟨hA₀, hA₁⟩
  let ρ : G →* Equiv.Perm (n → k) := glToPerm π
  let ρ' : G →* Equiv.Perm (n → k) := glToPerm (invTransposeGL.toMonoidHom.comp π)
  let W₀ : Finset (n → k) := (Finset.univ.filter (· ≠ (0 : m → k))).image (fun v ↦ A₀ *ᵥ v)
  let W₁ : Finset (n → k) := (Finset.univ.filter (· ≠ (0 : m → k))).image (fun v ↦ A₁ *ᵥ v)
  let f₀ (x : n → k) : ℝ := if x ∈ W₀ then 1 else 0
  let f₁ (y : n → k) : ℝ := (if A₁ᵀ *ᵥ y = 0 then (1 : ℝ) else 0) - Q⁻¹
  -- Step 2a: Relate `(q - 1) * Θ {det Z = 0}` to the bilinear sum `∑ Θ(s) ∑ f₀(x) f₁(ρ s x)`.
  have hW₀_card : (W₀.card : ℝ) = Q - 1 := by
    have h_card : W₀.card = Fintype.card k ^ Fintype.card m - 1 := by
      rw [Finset.card_image_of_injective _ hA₀]
      have h_all : (Finset.univ.filter (· ≠ (0 : m → k))).card + 1 = Fintype.card (m → k) := by
        have h_er := Finset.card_erase_add_one (Finset.mem_univ (0 : m → k))
        rw [Finset.card_univ] at h_er
        rw [show Finset.univ.filter (· ≠ (0 : m → k)) = Finset.univ.erase 0 by ext v; simp]
        exact h_er
      rw [Fintype.card_fun] at h_all
      omega
    rw [h_card, Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos)]
    simp [Q, q]
  have h_row_count (s : G) :
      (#{v : m → k | v ≠ 0 ∧ (A₁ᵀ * (π s).val * A₀) *ᵥ v = 0} : ℝ) =
        (1 - Q⁻¹) + ∑ x : n → k, f₀ x * f₁ (ρ s x) := by
    have h_bij :
        #{v : m → k | v ≠ 0 ∧ (A₁ᵀ * (π s).val * A₀) *ᵥ v = 0} =
          #{x ∈ W₀ | A₁ᵀ *ᵥ (ρ s x) = 0} := by
      refine Finset.card_bij (fun v _ ↦ A₀ *ᵥ v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, W₀, Finset.mem_image] at hv ⊢
        refine ⟨⟨v, hv.1, rfl⟩, ?_⟩
        change A₁ᵀ *ᵥ ((π s).val *ᵥ (A₀ *ᵥ v)) = 0
        rw [mulVec_mulVec, mulVec_mulVec]
        exact hv.2
      · intro v₁ _ v₂ _ h; exact hA₀ h
      · intro x hx
        simp only [Finset.mem_filter, W₀, Finset.mem_image, Finset.mem_univ, true_and] at hx
        rcases hx with ⟨⟨v, hv, rfl⟩, hx0⟩
        refine ⟨v, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hv, ?_⟩
        change A₁ᵀ *ᵥ ((π s).val *ᵥ (A₀ *ᵥ v)) = 0 at hx0
        rw [mulVec_mulVec, mulVec_mulVec] at hx0
        exact hx0
    rw [h_bij]
    have h_expand : ∑ x : n → k, f₀ x * f₁ (ρ s x) =
        (#{x ∈ W₀ | A₁ᵀ *ᵥ (ρ s x) = 0} : ℝ) - (W₀.card : ℝ) * Q⁻¹ := by
      simp only [f₀, f₁, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
      congr 1
      simp only [mul_one]
    rw [h_expand, hW₀_card]
    have hQ_ne : Q ≠ 0 := hQ_pos.ne'
    field_simp
    ring
  have h_lhs_le :
      (q - 1) * ∑ s : G with (A₁ᵀ * (π s).val * A₀).det = 0, Θ s ≤
        (1 - Q⁻¹) * ∑ s : G, Θ s + ∑ s : G, Θ s * ∑ x : n → k, f₀ x * f₁ (ρ s x) := by
    have h_step :
        (q - 1) * ∑ s : G with (A₁ᵀ * (π s).val * A₀).det = 0, Θ s ≤
          ∑ s : G, (#{v : m → k | v ≠ 0 ∧ (A₁ᵀ * (π s).val * A₀) *ᵥ v = 0} : ℝ) * Θ s := by
      rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_le_sum fun s _ ↦ ?_
      split_ifs with hs
      · apply mul_le_mul_of_nonneg_right _ (hΘ s)
        have h_ker := card_le_card_filter_mulVec_eq_zero hs
        have h_split : #{v : m → k | v ≠ 0 ∧ (A₁ᵀ * (π s).val * A₀) *ᵥ v = 0} + 1 =
            #{v : m → k | (A₁ᵀ * (π s).val * A₀) *ᵥ v = 0} := by
          have h0 : (0 : m → k) ∈ Finset.univ.filter (fun v ↦ (A₁ᵀ * (π s).val * A₀) *ᵥ v = 0) := by
            simp
          have h_er := Finset.card_erase_add_one h0
          rw [← h_er]
          congr 2; ext v
          simp [and_comm]
        have : (Fintype.card k : ℝ) - 1 ≤
            (#{v : m → k | v ≠ 0 ∧ (A₁ᵀ * (π s).val * A₀) *ᵥ v = 0} : ℝ) := by
          have h_nat : Fintype.card k ≤
              #{v : m → k | v ≠ 0 ∧ (A₁ᵀ * (π s).val * A₀) *ᵥ v = 0} + 1 := by omega
          have h_real : (Fintype.card k : ℝ) ≤
              (#{v : m → k | v ≠ 0 ∧ (A₁ᵀ * (π s).val * A₀) *ᵥ v = 0} : ℝ) + 1 := by
            exact_mod_cast h_nat
          linarith
        exact this
      · exact mul_nonneg (Nat.cast_nonneg _) (hΘ s)
    calc (q - 1) * ∑ s : G with (A₁ᵀ * (π s).val * A₀).det = 0, Θ s
        ≤ ∑ s : G, (#{v : m → k | v ≠ 0 ∧ (A₁ᵀ * (π s).val * A₀) *ᵥ v = 0} : ℝ) * Θ s := h_step
      _ = ∑ s : G, ((1 - Q⁻¹) + ∑ x : n → k, f₀ x * f₁ (ρ s x)) * Θ s := by
          simp_rw [h_row_count]
      _ = (1 - Q⁻¹) * ∑ s : G, Θ s + ∑ s : G, Θ s * ∑ x : n → k, f₀ x * f₁ (ρ s x) := by
          simp_rw [add_mul, Finset.sum_add_distrib]
          congr 1
          · rw [Finset.mul_sum]
          · apply Finset.sum_congr rfl; intro s _; ring
  -- Step 2b: Bound the `f₀` quadratic form by `Q² Y`.
  have h_norm0 : ∑ s : G, Θ s * ∑ x : n → k, f₀ x * f₀ (ρ s x) ≤ Q ^ 2 * Y := by
    have h_eq : ∑ s : G, Θ s * ∑ x : n → k, f₀ x * f₀ (ρ s x) =
        ∑ x ∈ W₀, ∑ y ∈ W₀, ∑ s : G with ρ s x = y, Θ s := by
      have h_in (s : G) :
          ∑ x : n → k, f₀ x * f₀ (ρ s x) = ∑ x ∈ W₀, ∑ y ∈ W₀, if ρ s x = y then (1 : ℝ) else 0 := by
        calc ∑ x : n → k, f₀ x * f₀ (ρ s x)
            = ∑ x ∈ W₀, if ρ s x ∈ W₀ then (1 : ℝ) else 0 := by
              simp only [f₀, ite_mul, one_mul, zero_mul, ← Finset.sum_filter,
                Finset.filter_mem_eq_inter, Finset.univ_inter]
          _ = ∑ x ∈ W₀, ∑ y ∈ W₀, if ρ s x = y then (1 : ℝ) else 0 := by
              apply Finset.sum_congr rfl; intro x _
              simp
      simp_rw [h_in, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro s _
      simp [mul_ite]
    rw [h_eq]
    have h_pair (x y : n → k) (hx : x ∈ W₀) (hy : y ∈ W₀) :
        ∑ s : G with ρ s x = y, Θ s ≤ Y := by
      have h_fix (z : n → k) (hz : z ∈ W₀) : ∑ s : G with ρ s z = z, Θ s ≤ Y := by
        simp only [W₀, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rcases hz with ⟨v, hv, rfl⟩
        have := h_fix₀ v hv
        convert this using 2; ext s
        simp [ρ, glToPerm, eq_comm]
      calc ∑ s : G with ρ s x = y, Θ s
          ≤ √(∑ s : G with ρ s y = y, Θ s) * √(∑ s : G with ρ s x = x, Θ s) :=
            sum_transport_le_sqrt_mul_sqrt hu ρ x y
        _ ≤ √Y * √Y := mul_le_mul (Real.sqrt_le_sqrt (h_fix y hy))
            (Real.sqrt_le_sqrt (h_fix x hx)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Y := Real.mul_self_sqrt hY
    calc ∑ x ∈ W₀, ∑ y ∈ W₀, ∑ s : G with ρ s x = y, Θ s
        ≤ ∑ _x ∈ W₀, ∑ _y ∈ W₀, Y :=
          Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ h_pair x y hx hy
      _ = (W₀.card : ℝ) ^ 2 * Y := by simp [sq, mul_assoc]
      _ ≤ Q ^ 2 * Y := by
          apply mul_le_mul_of_nonneg_right _ hY
          rw [hW₀_card]
          have h1 : (0 : ℝ) ≤ Q - 1 := by linarith [hq_ge1, hq_le_Q]
          nlinarith
  -- Step 2c: Bound the `f₁` quadratic form by `q ^ |n| * Y` using exact subspace intersection.
  have h_norm1 : ∑ s : G, Θ s * ∑ y : n → k, f₁ y * f₁ (ρ s y) ≤ q ^ Fintype.card n * Y := by
    have h_ker_card : (#{y : n → k | A₁ᵀ *ᵥ y = 0} : ℝ) * Q = q ^ Fintype.card n := by
      have h_all := card_orth_inter_eq A₁ hA₁ 1
      have h_lhs : #{y : n → k | A₁ᵀ *ᵥ y = 0 ∧ A₁ᵀ *ᵥ ((1 : GL n k) • y) = 0} =
          #{y : n → k | A₁ᵀ *ᵥ y = 0} := by
        congr 1; ext y; simp
      have h_rhs : #{p : (m → k) × (m → k) | invTransposeGL (1 : GL n k) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} =
          Fintype.card k ^ Fintype.card m := by
        have h_eq : #{p : (m → k) × (m → k) | invTransposeGL (1 : GL n k) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} =
            Fintype.card (m → k) := by
          refine Finset.card_bij (fun p _ ↦ p.1) (by simp) ?_ ?_
          · intro p₁ hp₁ p₂ hp₂ h1
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, map_one, one_smul] at hp₁ hp₂
            exact Prod.ext h1 (hA₁ (hp₁.symm.trans (by rw [h1]; exact hp₂)))
          · intro v _; exact ⟨(v, v), by simp, rfl⟩
        rw [h_eq, Fintype.card_fun]
      rw [h_lhs, h_rhs] at h_all
      have hQ_ne : Q ≠ 0 := hQ_pos.ne'
      have h_pow : (Fintype.card k : ℝ) ^ (2 * Fintype.card m) = Q * Q := by
        simp [Q, q, two_mul, pow_add]
      rw [h_pow] at h_all
      have h_all' : (#{y : n → k | A₁ᵀ *ᵥ y = 0} : ℝ) * Q * Q = q ^ Fintype.card n * Q := by
        simpa [Q, q, mul_assoc] using h_all
      exact mul_right_cancel₀ hQ_ne h_all'
    have h_inner_f1 (s : G) :
        ∑ y : n → k, f₁ y * f₁ (ρ s y) =
          q ^ Fintype.card n / Q ^ 2 *
            (#{p : (m → k) × (m → k) | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
              invTransposeGL (π s) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} : ℝ) := by
      have h_s1 : ∑ y : n → k, (if A₁ᵀ *ᵥ y = 0 then (1 : ℝ) else 0) =
          (#{y : n → k | A₁ᵀ *ᵥ y = 0} : ℝ) := by simp [Finset.sum_boole]
      have h_s2 : ∑ y : n → k, (if A₁ᵀ *ᵥ (ρ s y) = 0 then (1 : ℝ) else 0) =
          (#{y : n → k | A₁ᵀ *ᵥ y = 0} : ℝ) := by
        rw [Fintype.sum_equiv (ρ s) _ (fun z ↦ if A₁ᵀ *ᵥ z = 0 then (1 : ℝ) else 0) (fun _ ↦ rfl)]
        simp [Finset.sum_boole]
      have h_s12 : ∑ y : n → k, (if A₁ᵀ *ᵥ y = 0 then (1 : ℝ) else 0) *
          (if A₁ᵀ *ᵥ (ρ s y) = 0 then (1 : ℝ) else 0) =
          (#{y : n → k | A₁ᵀ *ᵥ y = 0 ∧ A₁ᵀ *ᵥ (π s • y) = 0} : ℝ) := by
        rw [← Finset.sum_boole]
        apply Finset.sum_congr rfl; intro y _
        change (if A₁ᵀ *ᵥ y = 0 then (1 : ℝ) else 0) * (if A₁ᵀ *ᵥ (π s • y) = 0 then 1 else 0) = _
        split_ifs <;> simp_all
      have h_exp : ∑ y : n → k, f₁ y * f₁ (ρ s y) =
          (#{y : n → k | A₁ᵀ *ᵥ y = 0 ∧ A₁ᵀ *ᵥ (π s • y) = 0} : ℝ) -
            q ^ Fintype.card n / Q ^ 2 := by
        have h_expand : ∀ y : n → k, f₁ y * f₁ (ρ s y) =
            (if A₁ᵀ *ᵥ y = 0 then (1 : ℝ) else 0) * (if A₁ᵀ *ᵥ (ρ s y) = 0 then 1 else 0) -
            Q⁻¹ * (if A₁ᵀ *ᵥ y = 0 then 1 else 0) -
            Q⁻¹ * (if A₁ᵀ *ᵥ (ρ s y) = 0 then 1 else 0) +
            Q⁻¹ * Q⁻¹ := fun y ↦ by dsimp [f₁]; ring
        simp_rw [h_expand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
          h_s1, h_s2, h_s12, Finset.sum_const, Finset.card_univ, Fintype.card_fun, nsmul_eq_mul]
        have hQ_ne : Q ≠ 0 := hQ_pos.ne'
        have h_k : (#{y : n → k | A₁ᵀ *ᵥ y = 0} : ℝ) = q ^ Fintype.card n / Q := by
          rw [eq_div_iff hQ_ne]; exact h_ker_card
        rw [h_k]
        push_cast
        change _ - Q⁻¹ * (q ^ Fintype.card n / Q) - Q⁻¹ * (q ^ Fintype.card n / Q) +
          Q⁻¹ * (q ^ Fintype.card n * Q⁻¹) = _
        field_simp
        ring
      rw [h_exp]
      have h_orth := card_orth_inter_eq A₁ hA₁ (π s)
      have h_pow : (Fintype.card k : ℝ) ^ (2 * Fintype.card m) = Q ^ 2 := by
        simp [Q, q, mul_comm, pow_mul]
      rw [h_pow] at h_orth
      have h_orth' : (#{y : n → k | A₁ᵀ *ᵥ y = 0 ∧ A₁ᵀ *ᵥ (π s • y) = 0} : ℝ) =
          q ^ Fintype.card n / Q ^ 2 *
            (#{p : (m → k) × (m → k) | invTransposeGL (π s) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} : ℝ) := by
        have hQ2 : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ_pos.ne'
        rw [div_mul_eq_mul_div, eq_div_iff hQ2]
        simpa [q] using h_orth
      rw [h_orth']
      have h_split_p :
          #{p : (m → k) × (m → k) | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
            invTransposeGL (π s) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} + 1 =
          #{p : (m → k) × (m → k) | invTransposeGL (π s) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} := by
        have h00 : ((0 : m → k), (0 : m → k)) ∈
            Finset.univ.filter (fun p : (m → k) × (m → k) ↦
              invTransposeGL (π s) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2) := by simp
        rw [← Finset.card_erase_add_one h00]
        congr 2; ext ⟨v₁, v₂⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
          Prod.mk.injEq, not_and_or]
        constructor
        · rintro ⟨hv1, hv2, heq⟩; exact ⟨Or.inl hv1, heq⟩
        · rintro ⟨hne, heq⟩
          have h12 : v₁ = 0 ↔ v₂ = 0 := by
            constructor
            · intro h; subst h
              have : A₁ *ᵥ v₂ = A₁ *ᵥ 0 := by simpa using heq.symm
              exact hA₁ this
            · intro h; subst h
              have : invTransposeGL (π s) • (A₁ *ᵥ v₁) = 0 := by simpa using heq
              have h0 : A₁ *ᵥ v₁ = 0 := by
                have := congrArg ((invTransposeGL (π s))⁻¹ • ·) this
                simpa [← mul_smul] using this
              exact hA₁ (by simpa using h0)
          rcases hne with h1 | h2
          · exact ⟨h1, mt h12.2 h1, heq⟩
          · exact ⟨mt h12.1 h2, h2, heq⟩
      have h_split_r :
          (#{p : (m → k) × (m → k) | invTransposeGL (π s) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} : ℝ) - 1 =
          (#{p : (m → k) × (m → k) | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
            invTransposeGL (π s) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} : ℝ) := by
        have : (#{p : (m → k) × (m → k) | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
            invTransposeGL (π s) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} : ℝ) + 1 =
            (#{p : (m → k) × (m → k) | invTransposeGL (π s) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} : ℝ) := by
          exact_mod_cast h_split_p
        linarith
      rw [← h_split_r]
      ring
    simp_rw [h_inner_f1]
    have h_factor :
        ∑ s : G, Θ s * (q ^ Fintype.card n / Q ^ 2 *
          (#{p : (m → k) × (m → k) | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
            invTransposeGL (π s) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} : ℝ)) =
        q ^ Fintype.card n / Q ^ 2 *
          ∑ x ∈ W₁, ∑ y ∈ W₁, ∑ s : G with ρ' s x = y, Θ s := by
      have h_cnt (s : G) :
          (#{p : (m → k) × (m → k) | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
            invTransposeGL (π s) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} : ℝ) =
          ∑ x ∈ W₁, ∑ y ∈ W₁, if ρ' s x = y then (1 : ℝ) else 0 := by
        have h_bij :
            #{p : (m → k) × (m → k) | p.1 ≠ 0 ∧ p.2 ≠ 0 ∧
              invTransposeGL (π s) • (A₁ *ᵥ p.1) = A₁ *ᵥ p.2} =
            (Finset.filter (fun xy : (n → k) × (n → k) ↦ ρ' s xy.1 = xy.2) (W₁ ×ˢ W₁)).card := by
          refine Finset.card_bij (fun p _ ↦ (A₁ *ᵥ p.1, A₁ *ᵥ p.2)) ?_ ?_ ?_
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, W₁,
              Finset.mem_image] at hp ⊢
            exact ⟨⟨⟨p.1, hp.1, rfl⟩, ⟨p.2, hp.2.1, rfl⟩⟩, by simpa [ρ', glToPerm] using hp.2.2⟩
          · intro p₁ _ p₂ _ h
            exact Prod.ext (hA₁ (congrArg Prod.fst h)) (hA₁ (congrArg Prod.snd h))
          · intro xy hxy
            simp only [Finset.mem_filter, Finset.mem_product, W₁, Finset.mem_image,
              Finset.mem_univ, true_and] at hxy
            rcases hxy with ⟨⟨⟨v₁, hv₁, hv₁_eq⟩, ⟨v₂, hv₂, hv₂_eq⟩⟩, heq⟩
            refine ⟨(v₁, v₂), ?_, Prod.ext hv₁_eq hv₂_eq⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨hv₁, hv₂, ?_⟩
            rw [← hv₁_eq, ← hv₂_eq] at heq
            simpa [ρ', glToPerm] using heq
        rw [h_bij, ← Finset.sum_boole, Finset.sum_product]
      simp_rw [h_cnt]
      rw [Finset.mul_sum]
      trans ∑ s : G, ∑ x ∈ W₁, ∑ y ∈ W₁,
          (q ^ Fintype.card n / Q ^ 2) * (if ρ' s x = y then Θ s else 0)
      · apply Finset.sum_congr rfl; intro s _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro y _
        split_ifs <;> ring
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro y _
      rw [Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro s _
      simp [mul_ite]
    rw [h_factor]
    have hW₁_card : (W₁.card : ℝ) = Q - 1 := by
      have h_card : W₁.card = Fintype.card k ^ Fintype.card m - 1 := by
        rw [Finset.card_image_of_injective _ hA₁]
        have h_all : (Finset.univ.filter (· ≠ (0 : m → k))).card + 1 = Fintype.card (m → k) := by
          have h_er := Finset.card_erase_add_one (Finset.mem_univ (0 : m → k))
          rw [Finset.card_univ] at h_er
          rw [show Finset.univ.filter (· ≠ (0 : m → k)) = Finset.univ.erase 0 by ext v; simp]
          exact h_er
        rw [Fintype.card_fun] at h_all
        omega
      rw [h_card, Nat.cast_sub (Nat.one_le_pow _ _ Fintype.card_pos)]
      simp [Q, q]
    have h_pair1 (x y : n → k) (hx : x ∈ W₁) (hy : y ∈ W₁) :
        ∑ s : G with ρ' s x = y, Θ s ≤ Y := by
      have h_fix (z : n → k) (hz : z ∈ W₁) : ∑ s : G with ρ' s z = z, Θ s ≤ Y := by
        simp only [W₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hz
        rcases hz with ⟨v, hv, rfl⟩
        have := h_fix₁ v hv
        convert this using 2; ext s
        simp [ρ', glToPerm, eq_comm]
      calc ∑ s : G with ρ' s x = y, Θ s
          ≤ √(∑ s : G with ρ' s y = y, Θ s) * √(∑ s : G with ρ' s x = x, Θ s) :=
            sum_transport_le_sqrt_mul_sqrt hu ρ' x y
        _ ≤ √Y * √Y := mul_le_mul (Real.sqrt_le_sqrt (h_fix y hy))
            (Real.sqrt_le_sqrt (h_fix x hx)) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        _ = Y := Real.mul_self_sqrt hY
    have h_sum1 : ∑ x ∈ W₁, ∑ y ∈ W₁, ∑ s : G with ρ' s x = y, Θ s ≤ Q ^ 2 * Y := by
      calc ∑ x ∈ W₁, ∑ y ∈ W₁, ∑ s : G with ρ' s x = y, Θ s
          ≤ ∑ _x ∈ W₁, ∑ _y ∈ W₁, Y :=
            Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun y hy ↦ h_pair1 x y hx hy
        _ = (W₁.card : ℝ) ^ 2 * Y := by simp [sq, mul_assoc]
        _ ≤ Q ^ 2 * Y := by
            apply mul_le_mul_of_nonneg_right _ hY
            rw [hW₁_card]
            have h1 : (0 : ℝ) ≤ Q - 1 := by linarith [hq_ge1, hq_le_Q]
            nlinarith
    have h_coef_nn : 0 ≤ q ^ Fintype.card n / Q ^ 2 := by positivity
    calc q ^ Fintype.card n / Q ^ 2 * ∑ x ∈ W₁, ∑ y ∈ W₁, ∑ s : G with ρ' s x = y, Θ s
        ≤ q ^ Fintype.card n / Q ^ 2 * (Q ^ 2 * Y) :=
          mul_le_mul_of_nonneg_left h_sum1 h_coef_nn
      _ = q ^ Fintype.card n * Y := by
          have hQ2 : Q ^ 2 ≠ 0 := pow_ne_zero 2 hQ_pos.ne'
          field_simp
  -- Step 2d: Combine via Cauchy–Schwarz and finish.
  have h_bilin : ∑ s : G, Θ s * ∑ x : n → k, f₀ x * f₁ (ρ s x) ≤
      Q * √(q ^ Fintype.card n) * Y := by
    calc ∑ s : G, Θ s * ∑ x : n → k, f₀ x * f₁ (ρ s x)
        ≤ √(∑ s : G, Θ s * ∑ y : n → k, f₁ y * f₁ (ρ s y)) *
          √(∑ s : G, Θ s * ∑ x : n → k, f₀ x * f₀ (ρ s x)) :=
          bilinear_le_sqrt_mul_sqrt hu ρ f₀ f₁
      _ ≤ √(q ^ Fintype.card n * Y) * √(Q ^ 2 * Y) :=
          mul_le_mul (Real.sqrt_le_sqrt h_norm1) (Real.sqrt_le_sqrt h_norm0)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Q * √(q ^ Fintype.card n) * Y := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity),
            Real.sqrt_sq hQ_pos.le]
          have hYsq : √Y * √Y = Y := Real.mul_self_sqrt hY
          calc √(q ^ Fintype.card n) * √Y * (Q * √Y)
              = Q * √(q ^ Fintype.card n) * (√Y * √Y) := by ring
            _ = Q * √(q ^ Fintype.card n) * Y := by rw [hYsq]
  have h_one_sub : (1 - Q⁻¹) * ∑ s : G, Θ s ≤ ∑ s : G, Θ s := by
    have : 0 ≤ Q⁻¹ * ∑ s : G, Θ s := mul_nonneg (inv_nonneg.2 hQ_pos.le) h_tot_nn
    linarith
  have h_sub_le : ∑ s : G with (A₁ᵀ * (π s).val * A₀).det = 0, Θ s ≤ ∑ s : G, Θ s :=
    Finset.sum_le_univ_sum_of_nonneg hΘ
  linarith

end MainTheorem

end PositiveTypeBypass

#print axioms PositiveTypeBypass.card_mul_sum_det_eq_zero_le

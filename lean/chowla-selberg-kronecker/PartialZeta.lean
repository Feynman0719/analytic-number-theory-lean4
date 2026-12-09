import ClassLattice

open NumberField Module Ideal
open scoped nonZeroDivisors UpperHalfPlane
noncomputable section
namespace KroneckerClass

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

private theorem epstein_pos (τ : ℍ) {s : ℝ} (hs : 1 < s) : 0 < KroneckerLimit.epsteinZeta τ s := by
  apply (KroneckerLimit.summable_epstein τ hs).tsum_pos _ ((0,1) : ℤ × ℤ)
  · simp [KroneckerLimit.term, Real.rpow_pos_of_pos τ.im_pos]
  · intro v; unfold KroneckerLimit.term; positivity

theorem partial_zeta (hK : finrank ℚ K = 2) (σ : K →+* ℂ) (c : ClassGroup (𝓞 K)) :
    ∃ τ : ℍ, ∀ s : ℝ, 1 < s →
      HasSum (fun I : ClassIdeals c ↦ (absNorm I.val.val : ℝ)^(-s))
        (KroneckerLimit.epsteinZeta τ s / ((Nat.card (𝓞 K)ˣ : ℝ)*(areaScale K)^s)) := by
  classical
  obtain ⟨J,hJ⟩ := ClassGroup.mk0_surjective (c⁻¹)
  obtain ⟨τ,hτ⟩ := ideal_epstein_coords hK σ J
  obtain ⟨e,he⟩ := exists_ideal_point_equiv hJ
  let : Finite (𝓞 K)ˣ := finite_units hK
  let := Fintype.ofFinite (𝓞 K)ˣ
  refine ⟨τ, fun s hs ↦ ?_⟩
  let A := areaScale K
  let U := (𝓞 K)ˣ
  let C := (Nat.card U : ℝ)*A^s
  have hA : 0 < A := areaScale_pos
  have hC : 0 < C := mul_pos (Nat.cast_pos.mpr Nat.card_pos) (Real.rpow_pos_of_pos hA s)
  let f (x : J.val) := ((absNorm J.val:ℝ)*A)^s * ‖σ ((x:𝓞 K):K)‖^(-(2*s))
  let g (I : ClassIdeals c) := (absNorm I.val.val:ℝ)^(-s)
  let E := KroneckerLimit.epsteinZeta τ s
  have hE : 0 < E := epstein_pos τ hs
  have hn : ∑' x : J.val, f x = E := (hτ s).symm
  have hf : Summable f := by
    by_contra h
    exact hE.ne' (hn.symm.trans (tsum_eq_zero_of_not_summable h))
  let t : IdealPoints J ≃ {x : J.val // (x:𝓞 K) ≠ 0} :=
    ⟨fun x ↦ ⟨⟨x.val,x.property.1⟩,x.property.2⟩,
      fun x ↦ ⟨x.val.val,x.val.property,x.property⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
  have hsub : Function.support f ⊆ {x : J.val | (x:𝓞 K) ≠ 0} := by
    intro x hx h0
    exact hx (by simp [f,h0,Real.zero_rpow (show -(2*s) ≠ 0 by linarith)])
  have hpoint (p : ClassIdeals c × U) : f ((t (e p)).val) = A^s * g p.1 := by
    have H := norm_principal hK σ (e p).val
    rw [he, map_mul,Nat.cast_mul] at H
    change ((absNorm J.val:ℝ)*A)^s * ‖σ ((e p).val:K)‖^(-(2*s)) = _
    rw [show -(2*s) = (2:ℝ)*(-s) by ring, Real.rpow_mul (norm_nonneg _),
      Real.rpow_two, ← H, Real.mul_rpow (by positivity) hA.le,
      Real.mul_rpow (by positivity) (by positivity)]
    have hnJ : (0:ℝ) < absNorm J.val := Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J)
    have hcancel : (absNorm J.val:ℝ)^s * (absNorm J.val:ℝ)^(-s) = 1 := by
      rw [← Real.rpow_add hnJ,add_neg_cancel,Real.rpow_zero]
    dsimp [g]; linear_combination A^s*(absNorm p.1.val.val:ℝ)^(-s)*hcancel
  have hfull : HasSum (fun p : ClassIdeals c × U ↦ A^s * g p.1) E := by
    have hs' := (hf.subtype (fun x : J.val ↦ (x:𝓞 K) ≠ 0)).hasSum
    have hval : (∑' x : {x : J.val // (x:𝓞 K) ≠ 0}, (f ∘ Subtype.val) x) = E :=
      (tsum_subtype_eq_of_support_subset hsub).trans hn
    rw [hval] at hs'
    exact ((e.trans t).hasSum_iff.mpr hs').congr_fun (fun p ↦ (hpoint p).symm)
  have hsum := hfull.summable.prod.hasSum
  rw [← hfull.summable.tsum_prod, hfull.tsum_eq] at hsum
  have hscalar : HasSum (fun I ↦ C*g I) E := by
    apply hsum.congr_fun
    intro I
    simp [C, Nat.card_eq_fintype_card, tsum_fintype, nsmul_eq_mul, mul_assoc]
  exact (hscalar.div_const C).congr_fun (fun I ↦ by change g I = C*g I/C; field_simp)
end KroneckerClass

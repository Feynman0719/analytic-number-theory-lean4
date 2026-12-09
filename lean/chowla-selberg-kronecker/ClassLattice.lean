import IdealGeometry

open NumberField Module Ideal
open scoped nonZeroDivisors UpperHalfPlane
noncomputable section
namespace KroneckerClass

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

theorem finite_units (hK : finrank ℚ K = 2) : Finite (𝓞 K)ˣ := by
  have hu (u : (𝓞 K)ˣ) : u ∈ NumberField.Units.torsion K := by
    apply (NumberField.Units.mem_torsion K).mpr
    intro w
    have h := norm_principal hK w.embedding (u : 𝓞 K)
    rw [Ideal.span_singleton_eq_top.mpr u.isUnit] at h
    simp only [absNorm_top, Nat.cast_one, InfinitePlace.norm_embedding_eq] at h
    nlinarith [show 0 ≤ w (u : K) from (w.norm_embedding_eq _ ▸ norm_nonneg _)]
  exact Finite.of_injective (fun u : (𝓞 K)ˣ ↦ (⟨u,hu u⟩ : NumberField.Units.torsion K))
    (fun _ _ h ↦ congrArg Subtype.val h)

def areaScale (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.sqrt |(discr K : ℝ)| / 2

omit [IsTotallyComplex K] in
theorem areaScale_pos : 0 < areaScale K :=
  div_pos (Real.sqrt_pos_of_pos (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))) (by norm_num)

theorem ideal_epstein_coords (hK : finrank ℚ K = 2) (σ : K →+* ℂ) (J : (Ideal (𝓞 K))⁰) :
    ∃ τ : ℍ, ∀ s : ℝ, KroneckerLimit.epsteinZeta τ s =
      ∑' x : J.val, ((absNorm J.val : ℝ)*areaScale K)^s *
        ‖σ ((x:𝓞 K):K)‖^(-(2*s)) := by
  let b := idealBasis hK J
  let z (i : Fin 2) := σ ((b i:𝓞 K):K)
  have ha : KroneckerLimit.latticeArea (z 0) (z 1) = (absNorm J.val:ℝ)*areaScale K :=
    ideal_area hK σ J
  have hp := mul_pos (Nat.cast_pos.mpr (absNorm_pos_of_nonZeroDivisors J) : (0:ℝ)<_) (areaScale_pos (K := K))
  obtain ⟨τ,_,ht⟩ := KroneckerLimit.lattice_normalization (z 0) (z 1)
    (abs_pos.mp (hp.trans_eq ha.symm))
  let e := ((Equiv.prodComm ℤ ℤ).trans (finTwoArrowEquiv ℤ).symm).trans b.equivFun.symm.toEquiv
  refine ⟨τ, fun s ↦ ?_⟩
  rw [← ht, KroneckerLimit.latticeEpsteinZeta, ha, ← e.tsum_eq]
  apply tsum_congr
  intro p
  have he : σ (((e p : J.val):𝓞 K):K) = (p.1:ℂ)*z 1 + (p.2:ℂ)*z 0 := by
    change σ (((b.equivFun.symm ((finTwoArrowEquiv ℤ).symm (p.2,p.1)):J.val):𝓞 K):K) = _
    rw [b.equivFun_symm_apply, Fin.sum_univ_two]
    simp [z, zsmul_eq_mul, add_comm]
  rw [he]
end KroneckerClass

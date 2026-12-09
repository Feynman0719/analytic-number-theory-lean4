import PartialZeta
import Factorization

open NumberField Module Ideal Filter
open scoped nonZeroDivisors UpperHalfPlane Topology
noncomputable section
namespace KroneckerClass
variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

theorem class_epstein_decomposition_with_fibers (hK : finrank ℚ K = 2) (σ : K →+* ℂ) :
    ∃ τ : ClassGroup (𝓞 K) → ℍ,
      (∀ c (s : ℝ), 1 < s → HasSum (fun I : ClassIdeals c ↦ (absNorm I.val.val:ℝ)^(-s))
        (KroneckerLimit.epsteinZeta (τ c) s / ((Nat.card (𝓞 K)ˣ : ℝ)*(areaScale K)^s))) ∧
      ∀ s : ℝ, 1 < s →
      dedekindZeta K s = (((∑ c, KroneckerLimit.epsteinZeta (τ c) s) /
        ((Nat.card (𝓞 K)ˣ : ℝ)*(areaScale K)^s) : ℝ) : ℂ) := by
  classical
  choose τ ht using partial_zeta hK σ
  refine ⟨τ, ht, fun s hs ↦ ?_⟩
  let w := (Nat.card (𝓞 K)ˣ : ℝ)*(areaScale K)^s
  let Z := (∑ c, KroneckerLimit.epsteinZeta (τ c) s)/w
  let nrm (I : (Ideal (𝓞 K))⁰) := absNorm I.val
  let f (I : (Ideal (𝓞 K))⁰) := (nrm I : ℝ)^(-s)
  let e := Equiv.sigmaFiberEquiv (ClassGroup.mk0 (R := 𝓞 K))
  have hg : HasSum (fun c ↦ KroneckerLimit.epsteinZeta (τ c) s/w) Z := by
    simpa [Z,Finset.sum_div] using hasSum_fintype (fun c ↦ KroneckerLimit.epsteinZeta (τ c) s/w)
  have hσ : Summable (fun p ↦ f (e p)) :=
    (summable_sigma_of_nonneg (fun p ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)).mpr
      ⟨fun c ↦ (ht c s hs).summable, Summable.of_finite⟩
  have hall : HasSum f Z := e.hasSum_iff.mp (hg.sigma_of_hasSum (fun c ↦ ht c s hs) hσ)
  have hgr := Complex.hasSum_ofReal.mpr (hall.tsum_fiberwise nrm)
  apply HasSum.tsum_eq
  apply hgr.congr_fun
  intro n
  by_cases hn : n = 0
  · subst n
    rw [LSeries.term_zero]
    have hz (x : nrm ⁻¹' {0}) : f x.val = 0 := by
      have hh : nrm x.val = 0 := x.property
      exact False.elim ((absNorm_pos_of_nonZeroDivisors x.val).ne' hh)
    simp_rw [hz]; simp
  · let v : (nrm ⁻¹' {n}) ≃ {I : Ideal (𝓞 K) // absNorm I = n} :=
      ⟨fun x ↦ ⟨x.val.val,x.property⟩, fun I ↦ ⟨⟨I.val,absNorm_pos_iff_mem_nonZeroDivisors.mp
        (I.property.symm ▸ Nat.pos_of_ne_zero hn)⟩,I.property⟩,fun _ ↦ rfl,fun _ ↦ rfl⟩
    have H (x : nrm ⁻¹' {n}) : f x.val = (n:ℝ)^(-s) :=
      congrArg (fun k : ℕ ↦ (k:ℝ)^(-s)) (show nrm x.val = n from x.property)
    simp_rw [H]
    rw [tsum_const, nsmul_eq_mul, Nat.card_congr v, LSeries.term_of_ne_zero hn,
      Real.rpow_neg (Nat.cast_nonneg _), Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_natCast, Complex.ofReal_natCast, div_eq_mul_inv]
theorem class_epstein_decomposition (hK : finrank ℚ K = 2) (σ : K →+* ℂ) :
    ∃ τ : ClassGroup (𝓞 K) → ℍ, ∀ s : ℝ, 1 < s →
      dedekindZeta K s = (((∑ c, KroneckerLimit.epsteinZeta (τ c) s) /
        ((Nat.card (𝓞 K)ˣ : ℝ)*(areaScale K)^s) : ℝ) : ℂ) := by
  obtain ⟨τ,_,h⟩ := class_epstein_decomposition_with_fibers hK σ
  exact ⟨τ,h⟩
end KroneckerClass

import ClassLimit
import IdealFibers
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

open NumberField Module ComplexConjugate Ideal
open scoped nonZeroDivisors UpperHalfPlane
noncomputable section
set_option maxHeartbeats 2000000
namespace KroneckerClass

variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K]

private def pairEmb (hK : finrank ℚ K = 2) (σ : K →+* ℂ) : Fin 2 ≃ (K →ₐ[ℚ] ℂ) := by
  classical
  let v : Fin 2 → (K →+* ℂ) := ![σ, ComplexEmbedding.conjugate σ]
  have hn := (IsTotallyComplex.complexEmbedding_not_isReal σ).imp ComplexEmbedding.isReal_iff.mpr
  refine (Equiv.ofBijective v ((Fintype.bijective_iff_injective_and_card _).mpr ⟨?_,?_⟩)).trans
    (RingHom.equivRatAlgHom K ℂ)
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (hn hij) | exact False.elim (hn hij.symm)
  · rw [Fintype.card_fin, Embeddings.card,hK]

theorem norm_principal (hK : finrank ℚ K = 2) (σ : K →+* ℂ) (x : 𝓞 K) :
    (absNorm (Ideal.span {x}) : ℝ) = ‖σ (x:K)‖^2 := by
  classical
  let e := pairEmb hK σ
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ (x:K)
  rw [← e.prod_comp, Fin.prod_univ_two] at h
  change ((Algebra.norm ℚ (x:K):ℚ):ℂ) = σ (x:K)*conj (σ (x:K)) at h
  have hh := congrArg norm h
  rw [absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, ← Complex.norm_intCast]
  rw [← Algebra.coe_norm_int] at hh
  simpa [norm_mul, sq] using hh

private def ringBasis (hK : finrank ℚ K = 2) : Basis (Fin 2) ℤ (𝓞 K) :=
  (finBasis ℤ (𝓞 K)).reindex (finCongr ((RingOfIntegers.rank K).trans hK))

def idealBasis (hK : finrank ℚ K = 2) (J : (Ideal (𝓞 K))⁰) : Basis (Fin 2) ℤ J.val := by
  let V := J.val.restrictScalars ℤ
  have hV : finrank ℤ V = 2 := (Ideal.finrank_eq_finrank (ringBasis hK) J.val
    (nonZeroDivisors.coe_ne_zero J)).trans ((RingOfIntegers.rank K).trans hK)
  exact (finBasis ℤ V).reindex (finCongr hV)

private theorem ring_area (hK : finrank ℚ K = 2) (σ : K →+* ℂ) (B : Basis (Fin 2) ℤ (𝓞 K)) :
    KroneckerLimit.latticeArea (σ (B 0:K)) (σ (B 1:K)) = Real.sqrt |(discr K:ℝ)| / 2 := by
  let e := pairEmb hK σ
  let b := B.localizationLocalization ℚ (nonZeroDivisors ℤ) K
  have h := Algebra.discr_eq_det_embeddingsMatrixReindex_pow_two ℚ ℂ b e
  rw [Algebra.discr_localizationLocalization ℤ (nonZeroDivisors ℤ) K B, discr_eq_discr K B,
    Matrix.det_fin_two] at h
  let z := σ (B 0:K)
  let t := σ (B 1:K)
  have entry (i j : Fin 2) : Algebra.embeddingsMatrixReindex ℚ ℂ b e i j = e j (algebraMap (𝓞 K) K (B i)) := by
    change e j (b i) = _
    rw [show b i = _ from B.localizationLocalization_apply ℚ (nonZeroDivisors ℤ) K i]
  simp only [entry] at h
  change (((discr K:ℤ):ℚ):ℂ) = (z*conj t-conj z*t)^2 at h
  have hreal := congrArg Complex.re h
  simp only [Rat.cast_intCast, Complex.intCast_re, pow_two, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im] at hreal
  have hh : (discr K:ℝ) = -(2*(conj z*t).im)^2 := by
    rw [Complex.mul_im, Complex.conj_re, Complex.conj_im]; linarith only [hreal]
  change |(conj z*t).im| = _
  rw [hh, abs_neg, abs_of_nonneg (sq_nonneg (2*(conj z*t).im)), Real.sqrt_sq_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

private theorem area_combination (z t : ℂ) (a b c d : ℤ) :
    KroneckerLimit.latticeArea (a*z+b*t) (c*z+d*t) =
      |((a*d-b*c:ℤ):ℝ)| * KroneckerLimit.latticeArea z t := by
  rw [KroneckerLimit.latticeArea,KroneckerLimit.latticeArea,← abs_mul]
  congr 1
  simp [Complex.mul_im,Complex.mul_re]; ring

theorem ideal_area (hK : finrank ℚ K = 2) (σ : K →+* ℂ) (J : (Ideal (𝓞 K))⁰) :
    let b := idealBasis hK J
    KroneckerLimit.latticeArea (σ ((b 0:𝓞 K):K)) (σ ((b 1:𝓞 K):K)) =
      (absNorm J.val:ℝ) * (Real.sqrt |(discr K:ℝ)| / 2) := by
  let B := ringBasis hK
  let b := idealBasis hK J
  let M := B.toMatrix (fun i ↦ (b i:𝓞 K))
  let z (i : Fin 2) := σ (B i : K)
  have hrep (j : Fin 2) : σ ((b j:𝓞 K):K) = M 0 j*z 0 + M 1 j*z 1 := by
    have h := congrArg (fun u : 𝓞 K ↦ σ (u : K)) (B.sum_repr (b j:𝓞 K))
    simpa [M,z,Fin.sum_univ_two,Basis.toMatrix_apply,zsmul_eq_mul] using h.symm
  change KroneckerLimit.latticeArea (σ ((b 0:𝓞 K):K)) _ = _
  rw [hrep 0,hrep 1,area_combination,ring_area hK σ B]
  congr 1
  have h := Ideal.natAbs_det_basis_change B J.val b
  change (M.det).natAbs = _ at h
  rw [← h, Matrix.det_fin_two, Nat.cast_natAbs, mul_comm (M 0 1), Int.cast_abs]
end KroneckerClass

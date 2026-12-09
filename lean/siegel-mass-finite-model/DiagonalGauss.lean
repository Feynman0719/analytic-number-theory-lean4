import IdealZetaGauss
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
open MeasureTheory
open scoped ComplexConjugate ENNReal
namespace SiegelMass
noncomputable section
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
def gaussLine (ψ : AddChar F ℂ) (b : F) := ∑ x : F, ψ (b*x^2)

theorem norm_gaussLine_sq (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (h₂ : (2:F) ≠ 0)
    {b : F} (hb : b ≠ 0) : ‖gaussLine ψ b‖ ^ 2 = Fintype.card F := by
  classical
  have shift (y : F) :
      (∑ x : F, ψ (b*x^2 + -(b*y^2))) = ∑ t : F, ψ (b*t^2) * ψ (y*(2*b*t)) := by
    rw [← Equiv.sum_comp (Equiv.addRight y) (fun x : F ↦ ψ (b*x^2 + -(b*y^2)))]
    apply Finset.sum_congr rfl
    intro x _
    rw [← ψ.map_add_eq_mul]
    congr 1
    change b*(x+y)^2 + -(b*y^2) = _
    ring
  have eval : gaussLine ψ b * conj (gaussLine ψ b) = Fintype.card F := by
    unfold gaussLine
    rw [map_sum,Finset.mul_sum]
    simp_rw [Finset.sum_mul, ← ψ.map_neg_eq_conj, ← ψ.map_add_eq_mul,shift]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, AddChar.sum_mulShift _ hψ]
    simp [h₂,hb,mul_ite]
  have H := congrArg norm eval
  simpa [norm_mul,sq] using H

def diagonalGauss (ψ : AddChar F ℂ) (b : F) (n : ℕ) : ℂ :=
  ∑ w : Fin n → F, ψ (∑ i, b*(w i)^2)

omit [DecidableEq F] in
theorem diagonalGauss_eq (ψ : AddChar F ℂ) (b : F) (n : ℕ) :
    diagonalGauss ψ b n = (gaussLine ψ b)^n := by
  classical
  have factor (s : Finset (Fin n)) (w : Fin n → F) :
      ψ (∑ i ∈ s, b*(w i)^2) = ∏ i ∈ s, ψ (b*(w i)^2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => simp [hi,ψ.map_add_eq_mul,ih]
  unfold diagonalGauss
  simp_rw [factor]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (x : F) ↦ ψ (b*x^2))]
  simp [gaussLine]

theorem lintegral_diagonalGauss_le_idealZeta [MeasurableSpace F] [MeasurableSingletonClass F]
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (h₂ : (2:F) ≠ 0)
    (μ : ℝ) (n : ℕ) (hn : 2*(μ+1) ≤ n) :
    ∫⁻ b, ENNReal.ofReal ‖diagonalGauss ψ b n‖ ∂Measure.count ≤
      idealZeta F μ * (Fintype.card F : ℝ≥0∞)^n := by
  classical
  let q : ℝ≥0∞ := Fintype.card F
  have hq : 1 ≤ q := by
    change (1 : ℝ≥0∞) ≤ (Fintype.card F : ℝ≥0∞)
    exact_mod_cast (Fintype.card_pos (α := F) : 1 ≤ _)
  have h0 : q ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hq)
  have ht : q ≠ ⊤ := ENNReal.natCast_ne_top _
  have estimate : q * q^((n:ℝ)/2) ≤ q^(-μ)*q^n := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_add _ _ h0 ht]
    calc
      _ = q^(1+(n:ℝ)/2) := by rw [ENNReal.rpow_add _ _ h0 ht,ENNReal.rpow_one]
      _ ≤ _ := ENNReal.rpow_le_rpow_of_exponent_le hq (by linarith)
  rw [lintegral_count,tsum_fintype]
  calc
    _ ≤ ∑ b : F, ((if b = 0 then q^n else 0) + q^((n:ℝ)/2)) := by
      apply Finset.sum_le_sum
      intro b _
      rw [diagonalGauss_eq,norm_pow]
      by_cases hb : b = 0
      · simp [hb,gaussLine,ENNReal.ofReal_pow,q]
      · have root := congrArg Real.sqrt (norm_gaussLine_sq ψ hψ h₂ hb)
        rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_eq_rpow] at root
        simp only [hb,ite_false,zero_add,root]
        rw [ENNReal.ofReal_pow (Real.rpow_nonneg (Nat.cast_nonneg _) _) n, ← ENNReal.ofReal_rpow_of_pos (Nat.cast_pos.mpr (Fintype.card_pos (α := F))), ← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
        simp [q,div_eq_mul_inv,mul_comm]
    _ = q^n + q*q^((n:ℝ)/2) := by simp [Finset.sum_add_distrib,nsmul_eq_mul,q]
    _ ≤ (1 + q^(-μ))*q^n := by rw [add_mul,one_mul];gcongr
    _ ≤ _ := by gcongr;exact field_zeta_lower μ
omit [Fintype F] in
/-- The conductor is the largest ideal on which the coefficient character is trivial.
The field has just the two conductor strata. -/
theorem field_conductor (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (b x : F) :
    ((ψ.mulShift b).mulShift x = 1) ↔ x ∈ (if b = 0 then ⊤ else ⊥ : Ideal F) := by
  rw [AddChar.mulShift_mulShift]
  by_cases hb : b = 0
  · simp [hb,AddChar.mulShift_zero]
  · by_cases hx : x = 0
    · simp [hb,hx,AddChar.mulShift_zero]
    · simp [hb,hx,hψ (mul_ne_zero hb hx)]

theorem lintegral_gauss_sum_le_idealZeta [MeasurableSpace F] [MeasurableSingletonClass F]
    (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (h₂ : (2:F) ≠ 0)
    (μ : ℝ) (n : ℕ) (hn : 2*(μ+1) ≤ n) :
    ∫⁻ b, ENNReal.ofReal ‖∫ w : Fin n → F, ψ (∑ i, b*(w i)^2) ∂Measure.count‖ ∂Measure.count ≤
      idealZeta F μ * (Measure.count (Set.univ : Set (Fin n → F))) := by
  simpa [diagonalGauss,Measure.count_apply_finite] using
    lintegral_diagonalGauss_le_idealZeta ψ hψ h₂ μ n hn
end
end SiegelMass

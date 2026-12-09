import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic
open MeasureTheory Set Filter
open scoped ENNReal
namespace SiegelMass
noncomputable section
variable (R : Type*) [CommRing R]
abbrev FiniteIdeal := {I : Ideal R // Finite (R ⧸ I)}
def index (I : FiniteIdeal R) : ℕ := Nat.card (R ⧸ I.val)
theorem index_pos (I : FiniteIdeal R) : 0 < index R I := by
  let := I.property
  exact Nat.card_pos
def idealZeta (μ : ℝ) : ℝ≥0∞ := ∑' I : FiniteIdeal R, (index R I : ℝ≥0∞)^(-μ)

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)
theorem lintegral_le_idealZeta_mul_of_countable [Countable (FiniteIdeal R)] (μ : ℝ)
    (f : X → ℝ≥0∞) (hf : Measurable f) (S : FiniteIdeal R → Set X)
    (hS : ∀ I, MeasurableSet (S I)) (V : ℝ≥0∞)
    (cover : ∀ᵐ x ∂ν, ∃ I, x ∈ S I ∧ (index R I : ℝ≥0∞)^μ * f x * ν (S I) ≤ V) :
    ∫⁻ x, f x ∂ν ≤ idealZeta R μ * V := by
  classical
  let T (I : FiniteIdeal R) := S I ∩ {x | (index R I : ℝ≥0∞)^μ*f x*ν (S I) ≤ V}
  have hm I : MeasurableSet (T I) := (hS I).inter (measurableSet_le (by fun_prop) measurable_const)
  have cov : (⋃ I, T I) =ᵐ[ν] univ := cover.mono fun x ⟨I,h⟩ ↦ by
    simp only [mem_univ,iff_true]; exact mem_iUnion.mpr ⟨I,h⟩
  have piece (I : FiniteIdeal R) : ∫⁻ x in T I, f x ∂ν ≤ (index R I : ℝ≥0∞)^(-μ)*V := by
    let a : ℝ≥0∞ := (index R I : ℝ≥0∞)^μ
    have hpos : 0 < (index R I : ℝ≥0∞) := Nat.cast_pos.mpr (index_pos R I)
    have ha : a ≠ 0 := (ENNReal.rpow_pos hpos (by finiteness)).ne'
    have ht : a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg' hpos (by finiteness)
    have h (x : X) (hx : x ∈ T I) : f x * ν (S I) ≤ a⁻¹*V := by
      calc
        _ = a⁻¹*(a*f x*ν (S I)) := by rw [← mul_assoc,← mul_assoc,ENNReal.inv_mul_cancel ha ht,one_mul]
        _ ≤ _ := mul_le_mul_right hx.2 _
    rw [ENNReal.rpow_neg]
    change _ ≤ a⁻¹*V
    by_cases hv : a⁻¹*V = ⊤
    · simp [hv]
    by_cases hs : ν (S I) = 0
    · have h0 : ν (T I) ≤ ν (S I) := measure_mono inter_subset_left
      have ht0 : ν (T I) = 0 := le_antisymm (h0.trans_eq hs) bot_le
      simp [Measure.restrict_eq_zero.mpr ht0]
    by_cases hinf : ν (S I) = ⊤
    · have H (x) (hx : x ∈ T I) : f x = 0 := by
        by_contra hn; have e := h x hx; rw [hinf,ENNReal.mul_top hn] at e
        exact hv (top_unique e)
      rw [setLIntegral_congr_fun (hm I) H]; simp
    calc
      _ ≤ ∫⁻ _ in T I, (a⁻¹*V)/ν (S I) ∂ν := setLIntegral_mono' (hm I) fun x hx ↦
        (ENNReal.le_div_iff_mul_le (.inl hs) (.inl hinf)).mpr (h x hx)
      _ ≤ ((a⁻¹*V)/ν (S I))*ν (S I) := by rw [setLIntegral_const]; gcongr; exact inter_subset_left
      _ = _ := ENNReal.div_mul_cancel hs hinf
  calc
    _ = ∫⁻ x in ⋃ I, T I, f x ∂ν := by rw [Measure.restrict_congr_set cov,Measure.restrict_univ]
    _ ≤ ∑' I, ∫⁻ x in T I, f x ∂ν := lintegral_iUnion_le _ _
    _ ≤ _ := (tsum_le_tsum piece).trans_eq ENNReal.tsum_mul_right

theorem lintegral_le_idealZeta_mul (μ : ℝ) (hζ : idealZeta R μ ≠ ⊤)
    (f : X → ℝ≥0∞) (hf : Measurable f) (S : FiniteIdeal R → Set X)
    (hS : ∀ I, MeasurableSet (S I)) (V : ℝ≥0∞)
    (cover : ∀ᵐ x ∂ν, ∃ I, x ∈ S I ∧ (index R I : ℝ≥0∞)^μ * f x * ν (S I) ≤ V) :
    ∫⁻ x, f x ∂ν ≤ idealZeta R μ * V := by
  have h := Summable.countable_support_ennreal hζ
  have pos (I : FiniteIdeal R) : (index R I : ℝ≥0∞)^(-μ) ≠ 0 :=
    (ENNReal.rpow_pos (Nat.cast_pos.mpr (index_pos R I)) (by finiteness)).ne'
  change (Function.support (fun I : FiniteIdeal R ↦ (index R I : ℝ≥0∞)^(-μ))).Countable at h
  have he : Function.support (fun I : FiniteIdeal R ↦ (index R I : ℝ≥0∞)^(-μ)) = univ :=
    eq_univ_of_forall pos
  rw [he,countable_univ_iff] at h
  exact lintegral_le_idealZeta_mul_of_countable R ν μ f hf S hS V cover
end
end SiegelMass

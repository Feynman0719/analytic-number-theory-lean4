module

public import W10DualPeriodization
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

@[expose] public section

namespace W10DualCellUnfold
open MeasureTheory Set Filter TopologicalSpace
open scoped SchwartzMap Topology

noncomputable def periodized (c : Measure ℝ) : Measure ℝ :=
  Measure.sum fun k : ℤ => c.map (fun x : ℝ => x + k)

/-- Unfold a compactly supported finite cell, counting boundary atoms exactly
as given by that cell. Uniform local decay supplies absolute integrability. -/
theorem unfold_integral (c : Measure ℝ) [IsFiniteMeasure c] (K : Compacts ℝ)
    (hc : ∀ᵐ x ∂c, x ∈ (K : Set ℝ)) (f : 𝓢(ℝ,ℂ)) :
    Integrable f (periodized c) ∧
      (∫ x, f x ∂periodized c) = ∫ x, ∑' k : ℤ, f (x + k) ∂c := by
  let F : C(ℝ,ℂ) := ⟨f, f.continuous⟩
  let bound : ℤ → ℝ := fun k => ‖(F.comp (ContinuousMap.addRight (k:ℝ))).restrict K‖
  have s : Summable bound := summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((isBigO_norm_restrict_cocompact F (by norm_num : (0:ℝ)<2)
      (f.isBigO_cocompact_rpow (-2)) K).comp_tendsto Int.tendsto_coe_cofinite)
  have pt (k : ℤ) : ∀ᵐ x ∂c, ‖f (x + k)‖ ≤ bound k := by
    filter_upwards [hc] with x hx
    exact ContinuousMap.norm_coe_le_norm ((F.comp (ContinuousMap.addRight (k:ℝ))).restrict K) (⟨x,hx⟩ : K)
  have intg (k : ℤ) : Integrable (fun x : ℝ => f (x+k)) c :=
    (integrable_const (μ:=c) (bound k)).mono'
      ((f.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable) (pt k)
  have ss : Summable (fun k : ℤ => ∫ x : ℝ, ‖f (x+k)‖ ∂c) := by
    apply Summable.of_nonneg_of_le (fun k => integral_nonneg (fun _ => norm_nonneg _)) _ (s.mul_left (c.real univ))
    intro k
    simpa [integral_const, smul_eq_mul] using
      (integral_mono_ae (intg k).norm (integrable_const (μ:=c) (bound k)) (pt k))
  have cont (k : ℤ) : Measurable (fun x : ℝ => x + k) := (continuous_id.add continuous_const).measurable
  have ht : Integrable f (periodized c) := by
    apply integrable_sum_measure
    · intro k
      exact (integrable_map_measure f.continuous.aestronglyMeasurable (cont k).aemeasurable).mpr (intg k)
    · simpa only [integral_map (cont _).aemeasurable f.continuous.norm.aestronglyMeasurable] using ss
  refine ⟨ht,?_⟩
  rw [periodized, integral_sum_measure ht, ← integral_tsum_of_summable_integral_norm intg ss]
  apply tsum_congr
  intro k
  exact integral_map (cont k).aemeasurable f.continuous.aestronglyMeasurable

end W10DualCellUnfold

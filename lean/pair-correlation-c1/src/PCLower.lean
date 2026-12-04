module
public import PCModes
public import PCOrigin
public import W10EPInfimum
@[expose] public section
namespace PC22
noncomputable section
open MeasureTheory Set TopologicalSpace W10DualWholePairing W10EPDensity
open scoped SchwartzMap
def lower : ℝ := 37187504835399 / 28160000000000
theorem coeff_nonneg (m : ℤ) : 0 ≤ (coeff 22 cell m).re := by
  rw [coefficient]
  exact all_modes m
theorem schwartz_lower (h : 𝓢(ℝ,ℝ)) (ha : Admissible h) : lower * h 0 ≤ cost h := by
  have : IsFiniteMeasure cell := W10CellSupport.vertex_cell_finite atomWeights knotWeights _ _ (by norm_num)
  obtain ⟨K,hK⟩ := W10CellSupport.vertex_cell_compact atomWeights knotWeights (1/64) 22 (by norm_num) (by norm_num)
  rw [lower, ← origin_mass]
  exact W10GridSchwartz.lower 22 (by norm_num) cell K hK coeff_nonneg unit_band h ha.2.1 ha.2.2.1 ha.2.2.2.2.2
theorem full_lower (h : ℝ → ℝ) (ha : Admissible h) : lower * h 0 ≤ cost h :=
  full_class lower schwartz_lower h ha
theorem infimum_lower : lower ≤ W10EPInfimum.C₁ :=
  W10EPInfimum.infimum_lower lower schwartz_lower
end
end PC22

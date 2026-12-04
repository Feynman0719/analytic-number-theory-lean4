module

public import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FunProp

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ENNReal

namespace W10CellSupport

/-- A finite family of translated/scaled finite measures is finite. -/
theorem finite_cell {N : ℕ} (b : Fin N → Measure ℝ) (d p : ℝ) [∀ j, IsFiniteMeasure (b j)] :
    IsFiniteMeasure (Measure.sum fun j => (b j).map (fun x : ℝ => (x+(j:ℝ)*d)/p)) := by
  rw [Measure.sum_fintype]
  infer_instance

/-- All cell translates of support [-d,d] fit in one compact interval after scaling. -/
theorem support_cell {N : ℕ} (b : Fin N → Measure ℝ) (d p : ℝ) (hd : 0 ≤ d)
    (hp : 0 < p) (hb : ∀ j, ∀ᵐ x ∂b j, x ∈ Icc (-d) d) :
    ∃ K : Compacts ℝ, ∀ᵐ x ∂(Measure.sum fun j => (b j).map (fun x : ℝ => (x+(j:ℝ)*d)/p)), x ∈ K := by
  refine ⟨⟨Icc ((-d)/p) (((N:ℝ)+1)*d/p), isCompact_Icc⟩, ?_⟩
  apply ae_sum_iff.mpr
  intro j
  have hm : Measurable (fun x : ℝ => (x+(j:ℝ)*d)/p) := by fun_prop
  apply (ae_map_iff hm.aemeasurable measurableSet_Icc).2
  filter_upwards [hb j] with x hx
  change (-d)/p ≤ (x+(j:ℝ)*d)/p ∧ (x+(j:ℝ)*d)/p ≤ ((N:ℝ)+1)*d/p
  have bound : (j:ℝ) ≤ (N:ℝ) := by exact_mod_cast j.isLt.le
  have nonneg : 0 ≤ (j:ℝ)*d := mul_nonneg (Nat.cast_nonneg _) hd
  constructor
  · apply (div_le_div_iff_of_pos_right hp).2
    linarith [hx.1]
  · apply (div_le_div_iff_of_pos_right hp).2
    nlinarith [hx.2,mul_le_mul_of_nonneg_right bound hd]

end W10CellSupport

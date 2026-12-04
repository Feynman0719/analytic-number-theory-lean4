module

public import W10CellSupport
public import W10DualVertexBase
public import W10DualGridPeriod

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ENNReal

namespace W10CellSupport
open W10DualVertex

theorem vertex_supported (a v d : ℝ) (hd : 0 < d) :
    ∀ᵐ x ∂base a v d, x ∈ Icc (-d) d := by
  rw [base, ae_add_measure_iff]
  constructor
  · apply Measure.ae_smul_measure
    exact (ae_dirac_iff measurableSet_Icc).2 ⟨by linarith,hd.le⟩
  · rw [ae_withDensity_iff (by dsimp [tent]; fun_prop)]
    apply ae_of_all
    intro x hn
    by_contra hc
    have hz := off d hd x fun h => hc (Ioc_subset_Icc_self h)
    simp [hz] at hn

theorem vertex_cell_finite {N : ℕ} (a v : Fin N → ℝ) (d p : ℝ) (hd : 0 < d) :
    IsFiniteMeasure (W10DualGridPeriod.cell (fun j => base (a j) (v j) d) d p) := by
  let : ∀ j, IsFiniteMeasure (base (a j) (v j) d) := fun j => finite_base _ _ _ hd
  exact finite_cell _ _ _

theorem vertex_cell_compact {N : ℕ} (a v : Fin N → ℝ) (d p : ℝ) (hd : 0 < d) (hp : 0 < p) :
    ∃ K : Compacts ℝ, ∀ᵐ x ∂(W10DualGridPeriod.cell (fun j => base (a j) (v j) d) d p), x ∈ K :=
  support_cell _ d p hd.le hp (fun _ => vertex_supported _ _ _ hd)

end W10CellSupport

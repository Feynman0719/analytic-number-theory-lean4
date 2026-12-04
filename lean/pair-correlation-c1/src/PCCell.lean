module
public import PCData
public import W10DualCells
public import W10GridSchwartz
public import W10BandLattice
public import W10DualActualModes
public import W10VertexCellSupport
@[expose] public section
namespace PC22
noncomputable section
open W10DualCells W10DualFixedPoint W10DualWholePairing W10DualRealPairing
open MeasureTheory Set TopologicalSpace
open scoped SchwartzMap
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
def atomWeights := weight (N:=1408) atoms.toList 640000000000
def knotWeights := weight (N:=1408) knots.toList 640000000000
def cell := W10DualGridPeriod.cell
    (fun j => W10DualVertex.base (atomWeights j) (knotWeights j) (1/64)) (1/64) 22
theorem coefficient (m : ℤ) : (coeff 22 cell m).re =
    W10DualModes.unscaled atomWeights knotWeights (1/64) m / 22 := by
  apply W10DualActualModes.identify (by decide)
  · intro j; unfold atomWeights weight; positivity
  · intro j; unfold knotWeights weight; positivity
  · norm_num
  · norm_num
  · norm_num

private theorem mesh : W10HostileBand.innerMesh 64 640000000000 atoms knots = true := by
  have low : ∀ i : Fin 64, i.val = 0 ∨ atomsTree.lookup i.val = 0 := by decide +kernel
  have ramp : ∀ i : Fin 65, 64 * knotsTree.lookup i.val = 640000000000 * i.val := by decide +kernel
  simp only [W10HostileBand.innerMesh, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · rw [← atoms_eq 0 (by decide)]; decide
  · simp [atoms]
  · simp [knots]
  · rw [← atoms_eq 64 (by decide)]; decide
  · intro i hi
    rw [← atoms_eq i (by omega)]
    exact low ⟨i,hi⟩
  · intro i hi
    rw [← knots_eq i (by omega)]
    exact ramp ⟨i,hi⟩

theorem same_weight {n : ℕ} (a : Array ℕ) (j : Fin n) :
    a[foldIndex n j.val]! = numerator a.toList j := by
  by_cases h : min j.val (n-j.val) < a.size <;> simp [numerator,foldIndex,List.getD_eq_getElem?_getD,h]

theorem unit_band : W10BandMesh.CellRestriction (spectralMeasure 22 cell) := by
  have hm : W10HostileBand.innerMesh 64 640000000000 atoms knots = true := mesh
  have hb := W10BandMesh.grid_restriction 1408 64 640000000000 atoms knots (by decide)
    (by decide) (by decide) (by decide) hm
  have he := W10BandMesh.spectral_eq 1408 64 640000000000 (by decide) 22 (by norm_num) (by norm_num) atoms knots
  norm_num only [Nat.cast_ofNat] at he
  rw [← he] at hb
  have ev : W10BandMesh.vertex 1408 64 640000000000 atoms knots =
      fun j => W10DualVertex.base (atomWeights j) (knotWeights j) (1/64) := by
    funext j
    simp only [W10BandMesh.vertex,atomWeights,knotWeights,weight,same_weight,Nat.cast_ofNat]
  rw [ev] at hb
  exact hb
end
end PC22

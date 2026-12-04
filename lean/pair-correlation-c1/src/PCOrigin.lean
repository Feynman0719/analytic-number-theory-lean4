module
public import PCCell
@[expose] public section
namespace PC22
noncomputable section
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000
open W10RGridReflection W10DualFixedPoint W10DualCells W10DualWholePairing
def total (t : W10RGridReflection.Tree Nat) : Nat → Nat
  | 0 => 0
  | k+1 => total t k + t.lookup (foldIndex 1408 k)
theorem total_eq (t : W10RGridReflection.Tree Nat) (k : Nat) :
    (total t k : ℝ) = ∑ j ∈ Finset.range k, (t.lookup (foldIndex 1408 j):ℝ) := by
  induction k with
  | zero => simp [total]
  | succ k ih => simp [total, ih, Finset.sum_range_succ]
theorem sum_weights (t : W10RGridReflection.Tree Nat) (a : Array Nat)
    (h : ∀ i, i ≤ 704 → t.lookup i = a[i]!) :
    (∑ j : Fin 1408, weight a.toList 640000000000 j) = total t 1408 / (640000000000:ℝ) := by
  rw [total_eq, ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hi : foldIndex 1408 i.val ≤ 704 := fold_le_half (Nat.le_of_lt i.isLt)
  rw [h _ hi,same_weight]
  rfl
theorem atom_total : total atomsTree 1408 = 11810162932314 := by decide +kernel
theorem knot_total : total knotsTree 1408 = 434149727064672 := by decide +kernel
theorem origin_mass : (coeff 22 cell 0).re = 37187504835399 / 28160000000000 := by
  rw [coefficient, W10DualModes.unscaled_zero]
  unfold atomWeights knotWeights
  rw [sum_weights _ _ atoms_eq, sum_weights _ _ knots_eq, atom_total,knot_total]
  norm_num
end
end PC22

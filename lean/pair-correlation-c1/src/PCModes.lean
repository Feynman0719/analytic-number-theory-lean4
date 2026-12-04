module
public import PCCell
public import W10GridDFT
public import W10BandLattice
public import PCGroup1
public import PCGroup65
public import PCGroup129
public import PCGroup193
public import PCGroup257
public import PCGroup321
public import PCGroup385
public import PCGroup449
public import PCGroup513
public import PCGroup577
public import PCGroup641

@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open W10RGridReflection W10DualFixedPoint W10DualCells W10DualModes
namespace PC22
noncomputable section
theorem margins (r : Nat) (hr : 0 < r) (hh : r ≤ 704) : finiteMargin 1408 64 640000000000 atoms knots centers r = true := by
  rw [← margin_eq 1408 64 640000000000 r (by decide) hh atomsTree knotsTree centersTree atoms knots centers atoms_eq knots_eq centers_eq]
  by_cases h1 : r < 65
  · exact group1 r (by omega) h1
  by_cases h65 : r < 129
  · exact group65 r (by omega) h65
  by_cases h129 : r < 193
  · exact group129 r (by omega) h129
  by_cases h193 : r < 257
  · exact group193 r (by omega) h193
  by_cases h257 : r < 321
  · exact group257 r (by omega) h257
  by_cases h321 : r < 385
  · exact group321 r (by omega) h321
  by_cases h385 : r < 449
  · exact group385 r (by omega) h385
  by_cases h449 : r < 513
  · exact group449 r (by omega) h449
  by_cases h513 : r < 577
  · exact group513 r (by omega) h513
  by_cases h577 : r < 641
  · exact group577 r (by omega) h577
  by_cases h641 : r < 705
  · exact group641 r (by omega) h641
  omega
theorem atoms_ident (j : Fin 1408) : atoms[foldIndex 1408 j.val]! = numerator atoms.toList j := by
  exact same_weight _ _
theorem knots_ident (j : Fin 1408) : knots[foldIndex 1408 j.val]! = numerator knots.toList j := by
  exact same_weight _ _

theorem finite_modes (r : ℕ) (hr : 0<r) (hh : 2*r≤1408) :
    0 ≤ gridDFT (weight (N:=1408) atoms.toList 640000000000) r ∧
    0 ≤ unscaled (weight (N:=1408) atoms.toList 640000000000) (weight knots.toList 640000000000) (1/64) r := by
  apply W10GridSound.from_integer_checks (n:=1408) (r:=r) (s:=64) (den:=640000000000) (by decide) hr (by decide) (by decide) hh atoms knots centers _ _ atoms_ident knots_ident
  · intro j hj
    have hjle : j ≤ 704 := by omega
    have hv : centersTree.lookup j ≤ fixedCos 1408 j := of_decide_eq_true (checked cos_checked j hjle)
    have hc := W10DualRealBounds.stored_cos_half_lower 1408 j (by decide) hj _ rfl
    rw [centers_eq j (by omega)] at hv
    apply le_trans _ hc
    exact sub_le_sub_right (by exact_mod_cast hv) _
  · exact margins r hr (by omega)

theorem all_modes (m : ℤ) : 0 ≤ unscaled (weight (N:=1408) atoms.toList 640000000000) (weight knots.toList 640000000000) (1/64) m / 22 := by
  apply div_nonneg _ (by norm_num)
  apply all_integer_coefficients (by decide) _ _ _ (by norm_num) _ _ finite_modes m
  · intro j; unfold weight; positivity
  · intro j; unfold weight; positivity
end
end PC22

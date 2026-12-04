module

public import W10DualTable20
public import W10DualTable24

@[expose] public section

/-! Independent test declarations. The internal atom at j=0 is included,
    the two boundary atoms are excluded, and both endpoint density knots
    must be known to recover the last affine mesh segment. -/
namespace W10HostileBand
open W10DualFixedPoint

/-- Tests all the denominator-cleared interpolation conditions for the open band. -/
def innerMesh (s den : Nat) (atoms knots : Array Nat) : Bool :=
  decide (atoms[0]! = den ∧ atoms.size > s ∧ knots.size > s ∧ atoms[s]! > 0) &&
  (List.range s).all (fun j => decide (j = 0 ∨ atoms[j]! = 0)) &&
  (List.range (s+1)).all (fun j => decide (s * knots[j]! = den * j))

theorem openMesh20 : innerMesh 20 200000000000 Grid20.atoms Grid20.knots = true :=
  by decide +kernel
theorem openMesh24 : innerMesh 16 160000000000 Grid24.atoms Grid24.knots = true :=
  by decide +kernel

/-- A rule purporting to hold beyond one residue period must reduce modulo N
    before applying the natural-number half-index fold. -/
theorem unreduced_fold20_fails :
    fixedCos 400 401 ≠ fixedCos 400 (401 % 400) := by decide +kernel
theorem unreduced_fold24_fails :
    fixedCos 384 385 ≠ fixedCos 384 (385 % 384) := by decide +kernel

/-- A closed-band claim that the only atom is at 0 would force this pair of
    arithmetic facts to be false. Each is an exact copy of archived input. -/
theorem endpoint20 : Grid20.atoms[20]! = 163843716989 := by decide +kernel
theorem endpoint24 : Grid24.atoms[16]! = 130186140667 := by decide +kernel

end W10HostileBand

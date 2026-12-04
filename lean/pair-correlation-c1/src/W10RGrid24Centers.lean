module

public import W10RGridReflection
public import W10DualTable24

@[expose] public section
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000
open W10RGridReflection
namespace W10DualFixedPoint.Grid24
theorem centers_checked : checkThrough (fun r => decide (centers[r]! = fixedCos 384 r)) 192 = true := by decide +kernel
theorem centers_all (r : Nat) (hh : r ≤ 192) : centers[r]! = fixedCos 384 r := of_decide_eq_true (checked centers_checked r hh)
end W10DualFixedPoint.Grid24

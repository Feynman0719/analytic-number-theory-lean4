module
public import PCData
@[expose] public section
open W10DualFixedPoint W10RGridReflection
namespace PC22

/-- The upward-rounded tent multiplier in units of 10⁻²⁰.
The stored center minus err is the downward-rounded cosine in units of 10⁻⁴⁴. -/
def roundFactor (r : Nat) (z : Int) : Int :=
  let a := 2*(scale-z+err)*(1408*(10:Int)^15)^2*(10:Int)^20
  let b := 64*scale*(2*(r:Int)*3141592653589793)^2
  (a+b-1)/b

def roundCheck (r : Nat) : Bool :=
  let A := dot 1408 r atomsTree centersTree 1408
  let V := dot 1408 r knotsTree centersTree 1408
  let z := centersTree.lookup r
  let m := roundFactor r z
  let F := 2*(scale-z+err)*(1408*piDen)^2
  let D := 64*scale*(2*(r:Int)*piFloor)^2
  decide (0 < D ∧ 0 ≤ F ∧ F*10^20 ≤ m*D ∧
    640000000000*scale < 10^8*A ∧
    640000000000*scale*10^20 < 10^8*(A*10^20+min V 0*m))

end PC22

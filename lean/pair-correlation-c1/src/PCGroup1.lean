module
public import ExactCheck1
public import ExactCheck9
public import ExactCheck17
public import ExactCheck25
public import ExactCheck33
public import ExactCheck41
public import ExactCheck49
public import ExactCheck57

public import PCRound
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open W10RGridReflection W10DualFixedPoint
namespace PC22
theorem group1 (r : Nat) (hr : 1 ≤ r) (hh : r < 65) : margin 1408 64 640000000000 r atomsTree knotsTree centersTree = true := by
  apply ordinary_of_round
  by_cases h1 : r < 9
  · have eqn : 1+(r-1) = r := by omega
    simpa only [eqn] using checked ck1 (r-1) (by omega)
  by_cases h9 : r < 17
  · have eqn : 9+(r-9) = r := by omega
    simpa only [eqn] using checked ck9 (r-9) (by omega)
  by_cases h17 : r < 25
  · have eqn : 17+(r-17) = r := by omega
    simpa only [eqn] using checked ck17 (r-17) (by omega)
  by_cases h25 : r < 33
  · have eqn : 25+(r-25) = r := by omega
    simpa only [eqn] using checked ck25 (r-25) (by omega)
  by_cases h33 : r < 41
  · have eqn : 33+(r-33) = r := by omega
    simpa only [eqn] using checked ck33 (r-33) (by omega)
  by_cases h41 : r < 49
  · have eqn : 41+(r-41) = r := by omega
    simpa only [eqn] using checked ck41 (r-41) (by omega)
  by_cases h49 : r < 57
  · have eqn : 49+(r-49) = r := by omega
    simpa only [eqn] using checked ck49 (r-49) (by omega)
  by_cases h57 : r < 65
  · have eqn : 57+(r-57) = r := by omega
    simpa only [eqn] using checked ck57 (r-57) (by omega)
  omega
end PC22

module
public import ExactCheck65
public import ExactCheck73
public import ExactCheck81
public import ExactCheck89
public import ExactCheck97
public import ExactCheck105
public import ExactCheck113
public import ExactCheck121

public import PCRound
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open W10RGridReflection W10DualFixedPoint
namespace PC22
theorem group65 (r : Nat) (hr : 65 ≤ r) (hh : r < 129) : margin 1408 64 640000000000 r atomsTree knotsTree centersTree = true := by
  apply ordinary_of_round
  by_cases h65 : r < 73
  · have eqn : 65+(r-65) = r := by omega
    simpa only [eqn] using checked ck65 (r-65) (by omega)
  by_cases h73 : r < 81
  · have eqn : 73+(r-73) = r := by omega
    simpa only [eqn] using checked ck73 (r-73) (by omega)
  by_cases h81 : r < 89
  · have eqn : 81+(r-81) = r := by omega
    simpa only [eqn] using checked ck81 (r-81) (by omega)
  by_cases h89 : r < 97
  · have eqn : 89+(r-89) = r := by omega
    simpa only [eqn] using checked ck89 (r-89) (by omega)
  by_cases h97 : r < 105
  · have eqn : 97+(r-97) = r := by omega
    simpa only [eqn] using checked ck97 (r-97) (by omega)
  by_cases h105 : r < 113
  · have eqn : 105+(r-105) = r := by omega
    simpa only [eqn] using checked ck105 (r-105) (by omega)
  by_cases h113 : r < 121
  · have eqn : 113+(r-113) = r := by omega
    simpa only [eqn] using checked ck113 (r-113) (by omega)
  by_cases h121 : r < 129
  · have eqn : 121+(r-121) = r := by omega
    simpa only [eqn] using checked ck121 (r-121) (by omega)
  omega
end PC22

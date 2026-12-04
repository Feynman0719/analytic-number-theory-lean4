module
public import ExactCheck385
public import ExactCheck393
public import ExactCheck401
public import ExactCheck409
public import ExactCheck417
public import ExactCheck425
public import ExactCheck433
public import ExactCheck441

public import PCRound
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open W10RGridReflection W10DualFixedPoint
namespace PC22
theorem group385 (r : Nat) (hr : 385 ≤ r) (hh : r < 449) : margin 1408 64 640000000000 r atomsTree knotsTree centersTree = true := by
  apply ordinary_of_round
  by_cases h385 : r < 393
  · have eqn : 385+(r-385) = r := by omega
    simpa only [eqn] using checked ck385 (r-385) (by omega)
  by_cases h393 : r < 401
  · have eqn : 393+(r-393) = r := by omega
    simpa only [eqn] using checked ck393 (r-393) (by omega)
  by_cases h401 : r < 409
  · have eqn : 401+(r-401) = r := by omega
    simpa only [eqn] using checked ck401 (r-401) (by omega)
  by_cases h409 : r < 417
  · have eqn : 409+(r-409) = r := by omega
    simpa only [eqn] using checked ck409 (r-409) (by omega)
  by_cases h417 : r < 425
  · have eqn : 417+(r-417) = r := by omega
    simpa only [eqn] using checked ck417 (r-417) (by omega)
  by_cases h425 : r < 433
  · have eqn : 425+(r-425) = r := by omega
    simpa only [eqn] using checked ck425 (r-425) (by omega)
  by_cases h433 : r < 441
  · have eqn : 433+(r-433) = r := by omega
    simpa only [eqn] using checked ck433 (r-433) (by omega)
  by_cases h441 : r < 449
  · have eqn : 441+(r-441) = r := by omega
    simpa only [eqn] using checked ck441 (r-441) (by omega)
  omega
end PC22

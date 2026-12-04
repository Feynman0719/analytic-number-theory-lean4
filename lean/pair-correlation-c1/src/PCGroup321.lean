module
public import ExactCheck321
public import ExactCheck329
public import ExactCheck337
public import ExactCheck345
public import ExactCheck353
public import ExactCheck361
public import ExactCheck369
public import ExactCheck377

public import PCRound
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open W10RGridReflection W10DualFixedPoint
namespace PC22
theorem group321 (r : Nat) (hr : 321 ≤ r) (hh : r < 385) : margin 1408 64 640000000000 r atomsTree knotsTree centersTree = true := by
  apply ordinary_of_round
  by_cases h321 : r < 329
  · have eqn : 321+(r-321) = r := by omega
    simpa only [eqn] using checked ck321 (r-321) (by omega)
  by_cases h329 : r < 337
  · have eqn : 329+(r-329) = r := by omega
    simpa only [eqn] using checked ck329 (r-329) (by omega)
  by_cases h337 : r < 345
  · have eqn : 337+(r-337) = r := by omega
    simpa only [eqn] using checked ck337 (r-337) (by omega)
  by_cases h345 : r < 353
  · have eqn : 345+(r-345) = r := by omega
    simpa only [eqn] using checked ck345 (r-345) (by omega)
  by_cases h353 : r < 361
  · have eqn : 353+(r-353) = r := by omega
    simpa only [eqn] using checked ck353 (r-353) (by omega)
  by_cases h361 : r < 369
  · have eqn : 361+(r-361) = r := by omega
    simpa only [eqn] using checked ck361 (r-361) (by omega)
  by_cases h369 : r < 377
  · have eqn : 369+(r-369) = r := by omega
    simpa only [eqn] using checked ck369 (r-369) (by omega)
  by_cases h377 : r < 385
  · have eqn : 377+(r-377) = r := by omega
    simpa only [eqn] using checked ck377 (r-377) (by omega)
  omega
end PC22

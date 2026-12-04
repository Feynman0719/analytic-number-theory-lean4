module
public import ExactCheck449
public import ExactCheck457
public import ExactCheck465
public import ExactCheck473
public import ExactCheck481
public import ExactCheck489
public import ExactCheck497
public import ExactCheck505

public import PCRound
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open W10RGridReflection W10DualFixedPoint
namespace PC22
theorem group449 (r : Nat) (hr : 449 ≤ r) (hh : r < 513) : margin 1408 64 640000000000 r atomsTree knotsTree centersTree = true := by
  apply ordinary_of_round
  by_cases h449 : r < 457
  · have eqn : 449+(r-449) = r := by omega
    simpa only [eqn] using checked ck449 (r-449) (by omega)
  by_cases h457 : r < 465
  · have eqn : 457+(r-457) = r := by omega
    simpa only [eqn] using checked ck457 (r-457) (by omega)
  by_cases h465 : r < 473
  · have eqn : 465+(r-465) = r := by omega
    simpa only [eqn] using checked ck465 (r-465) (by omega)
  by_cases h473 : r < 481
  · have eqn : 473+(r-473) = r := by omega
    simpa only [eqn] using checked ck473 (r-473) (by omega)
  by_cases h481 : r < 489
  · have eqn : 481+(r-481) = r := by omega
    simpa only [eqn] using checked ck481 (r-481) (by omega)
  by_cases h489 : r < 497
  · have eqn : 489+(r-489) = r := by omega
    simpa only [eqn] using checked ck489 (r-489) (by omega)
  by_cases h497 : r < 505
  · have eqn : 497+(r-497) = r := by omega
    simpa only [eqn] using checked ck497 (r-497) (by omega)
  by_cases h505 : r < 513
  · have eqn : 505+(r-505) = r := by omega
    simpa only [eqn] using checked ck505 (r-505) (by omega)
  omega
end PC22

module
public import ExactCheck513
public import ExactCheck521
public import ExactCheck529
public import ExactCheck537
public import ExactCheck545
public import ExactCheck553
public import ExactCheck561
public import ExactCheck569

public import PCRound
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open W10RGridReflection W10DualFixedPoint
namespace PC22
theorem group513 (r : Nat) (hr : 513 ≤ r) (hh : r < 577) : margin 1408 64 640000000000 r atomsTree knotsTree centersTree = true := by
  apply ordinary_of_round
  by_cases h513 : r < 521
  · have eqn : 513+(r-513) = r := by omega
    simpa only [eqn] using checked ck513 (r-513) (by omega)
  by_cases h521 : r < 529
  · have eqn : 521+(r-521) = r := by omega
    simpa only [eqn] using checked ck521 (r-521) (by omega)
  by_cases h529 : r < 537
  · have eqn : 529+(r-529) = r := by omega
    simpa only [eqn] using checked ck529 (r-529) (by omega)
  by_cases h537 : r < 545
  · have eqn : 537+(r-537) = r := by omega
    simpa only [eqn] using checked ck537 (r-537) (by omega)
  by_cases h545 : r < 553
  · have eqn : 545+(r-545) = r := by omega
    simpa only [eqn] using checked ck545 (r-545) (by omega)
  by_cases h553 : r < 561
  · have eqn : 553+(r-553) = r := by omega
    simpa only [eqn] using checked ck553 (r-553) (by omega)
  by_cases h561 : r < 569
  · have eqn : 561+(r-561) = r := by omega
    simpa only [eqn] using checked ck561 (r-561) (by omega)
  by_cases h569 : r < 577
  · have eqn : 569+(r-569) = r := by omega
    simpa only [eqn] using checked ck569 (r-569) (by omega)
  omega
end PC22

module
public import ExactCheck641
public import ExactCheck649
public import ExactCheck657
public import ExactCheck665
public import ExactCheck673
public import ExactCheck681
public import ExactCheck689
public import ExactCheck697

public import PCRound
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open W10RGridReflection W10DualFixedPoint
namespace PC22
theorem group641 (r : Nat) (hr : 641 ≤ r) (hh : r < 705) : margin 1408 64 640000000000 r atomsTree knotsTree centersTree = true := by
  apply ordinary_of_round
  by_cases h641 : r < 649
  · have eqn : 641+(r-641) = r := by omega
    simpa only [eqn] using checked ck641 (r-641) (by omega)
  by_cases h649 : r < 657
  · have eqn : 649+(r-649) = r := by omega
    simpa only [eqn] using checked ck649 (r-649) (by omega)
  by_cases h657 : r < 665
  · have eqn : 657+(r-657) = r := by omega
    simpa only [eqn] using checked ck657 (r-657) (by omega)
  by_cases h665 : r < 673
  · have eqn : 665+(r-665) = r := by omega
    simpa only [eqn] using checked ck665 (r-665) (by omega)
  by_cases h673 : r < 681
  · have eqn : 673+(r-673) = r := by omega
    simpa only [eqn] using checked ck673 (r-673) (by omega)
  by_cases h681 : r < 689
  · have eqn : 681+(r-681) = r := by omega
    simpa only [eqn] using checked ck681 (r-681) (by omega)
  by_cases h689 : r < 697
  · have eqn : 689+(r-689) = r := by omega
    simpa only [eqn] using checked ck689 (r-689) (by omega)
  by_cases h697 : r < 705
  · have eqn : 697+(r-697) = r := by omega
    simpa only [eqn] using checked ck697 (r-697) (by omega)
  omega
end PC22

module
public import ExactCheck577
public import ExactCheck585
public import ExactCheck593
public import ExactCheck601
public import ExactCheck609
public import ExactCheck617
public import ExactCheck625
public import ExactCheck633

public import PCRound
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open W10RGridReflection W10DualFixedPoint
namespace PC22
theorem group577 (r : Nat) (hr : 577 ≤ r) (hh : r < 641) : margin 1408 64 640000000000 r atomsTree knotsTree centersTree = true := by
  apply ordinary_of_round
  by_cases h577 : r < 585
  · have eqn : 577+(r-577) = r := by omega
    simpa only [eqn] using checked ck577 (r-577) (by omega)
  by_cases h585 : r < 593
  · have eqn : 585+(r-585) = r := by omega
    simpa only [eqn] using checked ck585 (r-585) (by omega)
  by_cases h593 : r < 601
  · have eqn : 593+(r-593) = r := by omega
    simpa only [eqn] using checked ck593 (r-593) (by omega)
  by_cases h601 : r < 609
  · have eqn : 601+(r-601) = r := by omega
    simpa only [eqn] using checked ck601 (r-601) (by omega)
  by_cases h609 : r < 617
  · have eqn : 609+(r-609) = r := by omega
    simpa only [eqn] using checked ck609 (r-609) (by omega)
  by_cases h617 : r < 625
  · have eqn : 617+(r-617) = r := by omega
    simpa only [eqn] using checked ck617 (r-617) (by omega)
  by_cases h625 : r < 633
  · have eqn : 625+(r-625) = r := by omega
    simpa only [eqn] using checked ck625 (r-625) (by omega)
  by_cases h633 : r < 641
  · have eqn : 633+(r-633) = r := by omega
    simpa only [eqn] using checked ck633 (r-633) (by omega)
  omega
end PC22

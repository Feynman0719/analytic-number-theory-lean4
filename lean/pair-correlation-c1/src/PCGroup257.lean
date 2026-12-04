module
public import ExactCheck257
public import ExactCheck265
public import ExactCheck273
public import ExactCheck281
public import ExactCheck289
public import ExactCheck297
public import ExactCheck305
public import ExactCheck313

public import PCRound
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open W10RGridReflection W10DualFixedPoint
namespace PC22
theorem group257 (r : Nat) (hr : 257 ≤ r) (hh : r < 321) : margin 1408 64 640000000000 r atomsTree knotsTree centersTree = true := by
  apply ordinary_of_round
  by_cases h257 : r < 265
  · have eqn : 257+(r-257) = r := by omega
    simpa only [eqn] using checked ck257 (r-257) (by omega)
  by_cases h265 : r < 273
  · have eqn : 265+(r-265) = r := by omega
    simpa only [eqn] using checked ck265 (r-265) (by omega)
  by_cases h273 : r < 281
  · have eqn : 273+(r-273) = r := by omega
    simpa only [eqn] using checked ck273 (r-273) (by omega)
  by_cases h281 : r < 289
  · have eqn : 281+(r-281) = r := by omega
    simpa only [eqn] using checked ck281 (r-281) (by omega)
  by_cases h289 : r < 297
  · have eqn : 289+(r-289) = r := by omega
    simpa only [eqn] using checked ck289 (r-289) (by omega)
  by_cases h297 : r < 305
  · have eqn : 297+(r-297) = r := by omega
    simpa only [eqn] using checked ck297 (r-297) (by omega)
  by_cases h305 : r < 313
  · have eqn : 305+(r-305) = r := by omega
    simpa only [eqn] using checked ck305 (r-305) (by omega)
  by_cases h313 : r < 321
  · have eqn : 313+(r-313) = r := by omega
    simpa only [eqn] using checked ck313 (r-313) (by omega)
  omega
end PC22

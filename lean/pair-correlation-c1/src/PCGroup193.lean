module
public import ExactCheck193
public import ExactCheck201
public import ExactCheck209
public import ExactCheck217
public import ExactCheck225
public import ExactCheck233
public import ExactCheck241
public import ExactCheck249

public import PCRound
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open W10RGridReflection W10DualFixedPoint
namespace PC22
theorem group193 (r : Nat) (hr : 193 ≤ r) (hh : r < 257) : margin 1408 64 640000000000 r atomsTree knotsTree centersTree = true := by
  apply ordinary_of_round
  by_cases h193 : r < 201
  · have eqn : 193+(r-193) = r := by omega
    simpa only [eqn] using checked ck193 (r-193) (by omega)
  by_cases h201 : r < 209
  · have eqn : 201+(r-201) = r := by omega
    simpa only [eqn] using checked ck201 (r-201) (by omega)
  by_cases h209 : r < 217
  · have eqn : 209+(r-209) = r := by omega
    simpa only [eqn] using checked ck209 (r-209) (by omega)
  by_cases h217 : r < 225
  · have eqn : 217+(r-217) = r := by omega
    simpa only [eqn] using checked ck217 (r-217) (by omega)
  by_cases h225 : r < 233
  · have eqn : 225+(r-225) = r := by omega
    simpa only [eqn] using checked ck225 (r-225) (by omega)
  by_cases h233 : r < 241
  · have eqn : 233+(r-233) = r := by omega
    simpa only [eqn] using checked ck233 (r-233) (by omega)
  by_cases h241 : r < 249
  · have eqn : 241+(r-241) = r := by omega
    simpa only [eqn] using checked ck241 (r-241) (by omega)
  by_cases h249 : r < 257
  · have eqn : 249+(r-249) = r := by omega
    simpa only [eqn] using checked ck249 (r-249) (by omega)
  omega
end PC22

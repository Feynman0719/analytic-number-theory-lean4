module
public import ExactCheck129
public import ExactCheck137
public import ExactCheck145
public import ExactCheck153
public import ExactCheck161
public import ExactCheck169
public import ExactCheck177
public import ExactCheck185

public import PCRound
@[expose] public section
set_option maxRecDepth 100000
set_option maxHeartbeats 20000000
open W10RGridReflection W10DualFixedPoint
namespace PC22
theorem group129 (r : Nat) (hr : 129 ≤ r) (hh : r < 193) : margin 1408 64 640000000000 r atomsTree knotsTree centersTree = true := by
  apply ordinary_of_round
  by_cases h129 : r < 137
  · have eqn : 129+(r-129) = r := by omega
    simpa only [eqn] using checked ck129 (r-129) (by omega)
  by_cases h137 : r < 145
  · have eqn : 137+(r-137) = r := by omega
    simpa only [eqn] using checked ck137 (r-137) (by omega)
  by_cases h145 : r < 153
  · have eqn : 145+(r-145) = r := by omega
    simpa only [eqn] using checked ck145 (r-145) (by omega)
  by_cases h153 : r < 161
  · have eqn : 153+(r-153) = r := by omega
    simpa only [eqn] using checked ck153 (r-153) (by omega)
  by_cases h161 : r < 169
  · have eqn : 161+(r-161) = r := by omega
    simpa only [eqn] using checked ck161 (r-161) (by omega)
  by_cases h169 : r < 177
  · have eqn : 169+(r-169) = r := by omega
    simpa only [eqn] using checked ck169 (r-169) (by omega)
  by_cases h177 : r < 185
  · have eqn : 177+(r-177) = r := by omega
    simpa only [eqn] using checked ck177 (r-177) (by omega)
  by_cases h185 : r < 193
  · have eqn : 185+(r-185) = r := by omega
    simpa only [eqn] using checked ck185 (r-185) (by omega)
  omega
end PC22

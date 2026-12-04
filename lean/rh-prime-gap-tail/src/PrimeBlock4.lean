import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block4 : List ℕ := [2311, 2357, 2399, 2447, 2477, 2521, 2557, 2609, 2659, 2711, 2753, 2803]
theorem blockCheck4 : coverTest 52 2802 2273 block4 = true := by
  simp only [block4,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

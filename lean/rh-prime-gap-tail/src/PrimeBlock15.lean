import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block15 : List ℕ := [8329, 8377, 8429, 8467, 8513, 8563, 8609, 8647, 8699, 8747, 8783, 8831]
theorem blockCheck15 : coverTest 52 8830 8293 block15 = true := by
  simp only [block15,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

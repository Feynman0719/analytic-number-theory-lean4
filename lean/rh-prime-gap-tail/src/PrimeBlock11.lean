import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block11 : List ℕ := [6133, 6173, 6221, 6271, 6323, 6373, 6421, 6473, 6521, 6571, 6619, 6661]
theorem blockCheck11 : coverTest 52 6660 6089 block11 = true := by
  simp only [block11,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

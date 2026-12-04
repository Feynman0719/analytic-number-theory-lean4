import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block12 : List ℕ := [6709, 6761, 6803, 6841, 6883, 6917, 6967, 7019, 7069, 7121, 7159, 7211]
theorem blockCheck12 : coverTest 52 7210 6661 block12 = true := by
  simp only [block12,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

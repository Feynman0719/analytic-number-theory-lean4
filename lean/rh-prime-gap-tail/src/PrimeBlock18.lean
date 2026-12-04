import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block18 : List ℕ := [9949, 9973, 10009, 10061, 10111, 10163, 10211, 10259, 10303, 10343, 10391, 10433]
theorem blockCheck18 : coverTest 52 10432 9907 block18 = true := by
  simp only [block18,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

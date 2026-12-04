import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block31 : List ℕ := [16981, 17033, 17077, 17123, 17167, 17209, 17257, 17299, 17351, 17401, 17449, 17497]
theorem blockCheck31 : coverTest 52 17496 16931 block31 = true := by
  simp only [block31,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

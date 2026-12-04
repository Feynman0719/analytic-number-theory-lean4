import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block22 : List ℕ := [12149, 12197, 12241, 12289, 12329, 12379, 12421, 12473, 12517, 12569, 12619, 12671]
theorem blockCheck22 : coverTest 52 12670 12101 block22 = true := by
  simp only [block22,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block8 : List ℕ := [4493, 4523, 4567, 4603, 4651, 4703, 4751, 4801, 4831, 4877, 4919, 4969]
theorem blockCheck8 : coverTest 52 4968 4447 block8 = true := by
  simp only [block8,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

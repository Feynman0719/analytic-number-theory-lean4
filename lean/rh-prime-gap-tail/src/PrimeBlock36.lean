import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block36 : List ℕ := [19661, 19709, 19759, 19801, 19853, 19891, 19937, 19979, 20029]
theorem blockCheck36 : coverTest 52 20028 19609 block36 = true := by
  simp only [block36,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

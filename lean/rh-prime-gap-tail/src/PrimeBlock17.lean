import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block17 : List ℕ := [9391, 9439, 9491, 9539, 9587, 9631, 9679, 9721, 9769, 9817, 9859, 9907]
theorem blockCheck17 : coverTest 52 9906 9343 block17 = true := by
  simp only [block17,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

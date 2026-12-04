import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block34 : List ℕ := [18637, 18679, 18731, 18773, 18803, 18839, 18869, 18919, 18959, 19009, 19051, 19087]
theorem blockCheck34 : coverTest 52 19086 18593 block34 = true := by
  simp only [block34,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

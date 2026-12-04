import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block1 : List ℕ := [643, 691, 743, 787, 839, 887, 937, 983, 1033, 1069, 1117, 1163]
theorem blockCheck1 : coverTest 52 1162 593 block1 = true := by
  simp only [block1,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

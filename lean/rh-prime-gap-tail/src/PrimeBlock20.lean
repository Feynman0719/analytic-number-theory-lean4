import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block20 : List ℕ := [11027, 11071, 11119, 11171, 11213, 11261, 11311, 11353, 11399, 11447, 11497, 11549]
theorem blockCheck20 : coverTest 52 11548 10987 block20 = true := by
  simp only [block20,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

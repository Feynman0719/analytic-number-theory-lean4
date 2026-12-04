import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block2 : List ℕ := [1213, 1259, 1307, 1327, 1373, 1423, 1471, 1523, 1571, 1621, 1669, 1721]
theorem blockCheck2 : coverTest 52 1720 1163 block2 = true := by
  simp only [block2,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

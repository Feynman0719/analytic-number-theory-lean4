import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block26 : List ℕ := [14303, 14347, 14389, 14437, 14489, 14537, 14563, 14593, 14639, 14683, 14731, 14783]
theorem blockCheck26 : coverTest 52 14782 14251 block26 = true := by
  simp only [block26,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

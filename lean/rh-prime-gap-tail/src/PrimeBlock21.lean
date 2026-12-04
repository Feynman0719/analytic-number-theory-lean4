import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block21 : List ℕ := [11597, 11633, 11681, 11731, 11783, 11833, 11867, 11909, 11959, 12011, 12049, 12101]
theorem blockCheck21 : coverTest 52 12100 11549 block21 = true := by
  simp only [block21,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

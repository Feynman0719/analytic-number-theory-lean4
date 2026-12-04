import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block10 : List ℕ := [5581, 5623, 5669, 5717, 5749, 5801, 5851, 5903, 5953, 5987, 6037, 6089]
theorem blockCheck10 : coverTest 52 6088 5531 block10 = true := by
  simp only [block10,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

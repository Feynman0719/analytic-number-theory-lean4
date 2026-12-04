import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block29 : List ℕ := [15907, 15959, 16007, 16057, 16103, 16141, 16193, 16231, 16273, 16319, 16369, 16421]
theorem blockCheck29 : coverTest 52 16420 15859 block29 = true := by
  simp only [block29,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

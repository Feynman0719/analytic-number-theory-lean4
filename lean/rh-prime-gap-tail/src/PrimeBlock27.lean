import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block27 : List ℕ := [14831, 14879, 14929, 14969, 15017, 15061, 15107, 15149, 15199, 15241, 15289, 15331]
theorem blockCheck27 : coverTest 52 15330 14783 block27 = true := by
  simp only [block27,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block30 : List ℕ := [16453, 16493, 16529, 16573, 16619, 16661, 16703, 16747, 16787, 16831, 16883, 16931]
theorem blockCheck30 : coverTest 52 16930 16421 block30 = true := by
  simp only [block30,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

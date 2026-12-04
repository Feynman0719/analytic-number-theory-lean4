import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block5 : List ℕ := [2851, 2903, 2953, 3001, 3049, 3089, 3137, 3187, 3229, 3271, 3323, 3373]
theorem blockCheck5 : coverTest 52 3372 2803 block5 = true := by
  simp only [block5,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

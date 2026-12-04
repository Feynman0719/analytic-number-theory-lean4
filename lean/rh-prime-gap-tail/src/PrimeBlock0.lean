import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block0 : List ℕ := [53, 103, 151, 199, 251, 293, 337, 389, 439, 491, 541, 593]
theorem blockCheck0 : coverTest 52 592 2 block0 = true := by
  simp only [block0,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

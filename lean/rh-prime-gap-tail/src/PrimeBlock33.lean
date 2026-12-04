import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block33 : List ℕ := [18089, 18133, 18181, 18233, 18269, 18313, 18353, 18401, 18451, 18503, 18553, 18593]
theorem blockCheck33 : coverTest 52 18592 18041 block33 = true := by
  simp only [block33,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

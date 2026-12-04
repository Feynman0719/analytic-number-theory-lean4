import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block6 : List ℕ := [3413, 3463, 3511, 3559, 3607, 3659, 3709, 3761, 3803, 3853, 3889, 3931]
theorem blockCheck6 : coverTest 52 3930 3373 block6 = true := by
  simp only [block6,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

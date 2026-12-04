import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block28 : List ℕ := [15383, 15427, 15473, 15511, 15559, 15607, 15649, 15683, 15733, 15773, 15823, 15859]
theorem blockCheck28 : coverTest 52 15858 15331 block28 = true := by
  simp only [block28,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

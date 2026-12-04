import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block23 : List ℕ := [12721, 12763, 12809, 12853, 12899, 12941, 12983, 13033, 13063, 13109, 13159, 13187]
theorem blockCheck23 : coverTest 52 13186 12671 block23 = true := by
  simp only [block23,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

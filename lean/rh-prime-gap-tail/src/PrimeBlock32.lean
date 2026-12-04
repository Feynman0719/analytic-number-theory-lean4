import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block32 : List ℕ := [17539, 17581, 17627, 17669, 17713, 17761, 17807, 17851, 17903, 17939, 17989, 18041]
theorem blockCheck32 : coverTest 52 18040 17497 block32 = true := by
  simp only [block32,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

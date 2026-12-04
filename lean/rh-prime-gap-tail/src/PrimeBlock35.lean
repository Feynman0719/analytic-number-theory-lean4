import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block35 : List ℕ := [19139, 19183, 19231, 19273, 19319, 19333, 19381, 19433, 19483, 19531, 19583, 19609]
theorem blockCheck35 : coverTest 52 19608 19087 block35 = true := by
  simp only [block35,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

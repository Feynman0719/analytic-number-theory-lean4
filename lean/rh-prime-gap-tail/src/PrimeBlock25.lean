import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block25 : List ℕ := [13729, 13781, 13831, 13883, 13933, 13967, 14011, 14057, 14107, 14159, 14207, 14251]
theorem blockCheck25 : coverTest 52 14250 13697 block25 = true := by
  simp only [block25,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

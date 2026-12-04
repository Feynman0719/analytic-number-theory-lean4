import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block3 : List ℕ := [1759, 1811, 1861, 1913, 1951, 2003, 2053, 2099, 2143, 2179, 2221, 2273]
theorem blockCheck3 : coverTest 52 2272 1721 block3 = true := by
  simp only [block3,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

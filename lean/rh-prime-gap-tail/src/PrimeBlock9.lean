import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block9 : List ℕ := [5021, 5059, 5107, 5153, 5197, 5237, 5281, 5333, 5381, 5431, 5483, 5531]
theorem blockCheck9 : coverTest 52 5530 4969 block9 = true := by
  simp only [block9,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

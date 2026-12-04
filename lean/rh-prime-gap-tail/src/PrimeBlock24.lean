import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block24 : List ℕ := [13229, 13267, 13313, 13339, 13381, 13421, 13469, 13513, 13553, 13597, 13649, 13697]
theorem blockCheck24 : coverTest 52 13696 13187 block24 = true := by
  simp only [block24,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

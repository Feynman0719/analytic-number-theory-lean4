import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block13 : List ℕ := [7253, 7297, 7349, 7393, 7433, 7481, 7529, 7577, 7621, 7673, 7723, 7759]
theorem blockCheck13 : coverTest 52 7758 7211 block13 = true := by
  simp only [block13,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

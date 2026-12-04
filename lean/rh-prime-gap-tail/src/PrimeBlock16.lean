import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block16 : List ℕ := [8867, 8893, 8941, 8971, 9013, 9059, 9109, 9161, 9209, 9257, 9293, 9343]
theorem blockCheck16 : coverTest 52 9342 8831 block16 = true := by
  simp only [block16,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block14 : List ℕ := [7793, 7841, 7883, 7933, 7963, 8011, 8059, 8111, 8161, 8209, 8243, 8293]
theorem blockCheck14 : coverTest 52 8292 7759 block14 = true := by
  simp only [block14,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

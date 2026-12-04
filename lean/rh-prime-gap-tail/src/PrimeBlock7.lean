import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block7 : List ℕ := [3967, 4019, 4057, 4099, 4139, 4177, 4229, 4273, 4297, 4349, 4397, 4447]
theorem blockCheck7 : coverTest 52 4446 3931 block7 = true := by
  simp only [block7,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

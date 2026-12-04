import TailSieve
namespace PrimeTail
set_option maxRecDepth 10000
def block19 : List ℕ := [10477, 10529, 10567, 10613, 10663, 10711, 10753, 10799, 10847, 10891, 10939, 10987]
theorem blockCheck19 : coverTest 52 10986 10433 block19 = true := by
  simp only [block19,coverTest,Bool.and_eq_true,decide_eq_true_eq]
  norm_num
end PrimeTail

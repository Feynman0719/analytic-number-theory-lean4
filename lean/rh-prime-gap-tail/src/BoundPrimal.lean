import TailTrig
import FastPrimalPlus
import FastPrimalMinus
namespace PrimeTail
open W8Bernstein
set_option maxRecDepth 20000
private theorem identityPrimalPlus : PrimalPlus.coeff = add [15203461563] primalTrig := by decide +kernel
private theorem signPrimalPlus (t : ℝ) : 0 ≤ trigSum (add [15203461563] primalTrig) t 0 := by
  rw [← identityPrimalPlus]
  exact spectral_nonneg _ _ PrimalPlus.power_identity PrimalPlus.lower (by decide +kernel) t
private theorem identityPrimalMinus : PrimalMinus.coeff = add [15203461563] (scale (-1) primalTrig) := by decide +kernel
private theorem signPrimalMinus (t : ℝ) : 0 ≤ trigSum (add [15203461563] (scale (-1) primalTrig)) t 0 := by
  rw [← identityPrimalMinus]
  exact spectral_nonneg _ _ PrimalMinus.power_identity PrimalMinus.lower (by decide +kernel) t
theorem primal_spectrum (t : ℝ) : |trigSum primalTrig t 0| ≤ 15203461563 := by
  have hp := signPrimalPlus t
  have hm := signPrimalMinus t
  simp [sum_add,sum_scale,trigSum] at hp hm
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end PrimeTail

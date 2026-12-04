import TailTrig
import FastDualPlus
import FastDualMinus
namespace PrimeTail
open W8Bernstein
set_option maxRecDepth 20000
private theorem identityDualPlus : DualPlus.coeff = add Data.majorant Data.mass := by decide +kernel
private theorem signDualPlus (t : ℝ) : 0 ≤ trigSum (add Data.majorant Data.mass) t 0 := by
  rw [← identityDualPlus]
  exact spectral_nonneg _ _ DualPlus.power_identity DualPlus.lower (by decide +kernel) t
private theorem identityDualMinus : DualMinus.coeff = add Data.majorant (scale (-1) Data.mass) := by decide +kernel
private theorem signDualMinus (t : ℝ) : 0 ≤ trigSum (add Data.majorant (scale (-1) Data.mass)) t 0 := by
  rw [← identityDualMinus]
  exact spectral_nonneg _ _ DualMinus.power_identity DualMinus.lower (by decide +kernel) t
theorem dual_spectrum (t : ℝ) : |trigSum Data.mass t 0| ≤ trigSum Data.majorant t 0 := by
  have hp := signDualPlus t
  have hm := signDualMinus t
  simp only [sum_add,sum_scale,Int.cast_neg,Int.cast_one,neg_mul,one_mul] at hp hm
  exact abs_le.mpr ⟨by linarith,by linarith⟩
end PrimeTail

import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic
open Complex Real
namespace SplineGap.Dual
abbrev GaussianInt := ℤ × ℤ
def imul (z w : GaussianInt) : GaussianInt :=
  (z.1*w.1-z.2*w.2,z.1*w.2+z.2*w.1)
noncomputable def interpret (q : ℤ) (z : GaussianInt) : ℂ := ⟨z.1/q,z.2/q⟩
theorem interpretMul {q : ℤ} (hq : q≠0) (z w : GaussianInt) :
    interpret (q*q) (imul z w) = interpret q z*interpret q w := by
  have h : (q:ℝ)≠0 := by exact_mod_cast hq
  apply Complex.ext <;> simp only [interpret,imul,mul_re,mul_im] <;> push_cast <;> field_simp

theorem residualBound {q : ℤ} (hq : 0<q) (z w v : GaussianInt)
    (h : |q*z.1-(imul w v).1|+|q*z.2-(imul w v).2|≤q) :
    ‖interpret q z-interpret q w*interpret q v‖≤1/(q:ℝ) := by
  have hq' : (0:ℝ)<q := by exact_mod_cast hq
  rw [←interpretMul hq.ne']
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [interpret,sub_re,sub_im,Int.cast_mul]
  have diff (a b : ℤ) : (a:ℝ)/q-(b:ℝ)/(q*q)=((q*a-b:ℤ):ℝ)/(q*q) := by push_cast; field_simp
  rw [diff,diff,abs_div,abs_div,abs_of_pos (mul_pos hq' hq'),←add_div]
  rw [div_le_div_iff₀ (mul_pos hq' hq') hq']
  have hr : |((q*z.1-(imul w v).1:ℤ):ℝ)|+|((q*z.2-(imul w v).2:ℤ):ℝ)|≤q := by exact_mod_cast h
  nlinarith only [mul_le_mul_of_nonneg_right hr hq'.le]

theorem normPairBound {q : ℤ} (hq : 0<q) (z : GaussianInt) (h : |z.1|+|z.2|≤2*q) :
    ‖interpret q z‖≤2 := by
  have hp : (0:ℝ)<q := by exact_mod_cast hq
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [interpret,abs_div,abs_of_pos hp,←add_div]
  apply (div_le_iff₀ hp).2
  exact_mod_cast h
end SplineGap.Dual

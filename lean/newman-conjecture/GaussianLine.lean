import SaddleScale
import HeatEntire

noncomputable section
open MeasureTheory Complex Real Set Filter
open scoped Topology
namespace Newman

def lineIntegral (ε : ℝ) (f : ℝ → ℂ) (k : ℂ) :=
  ∫ v : ℝ, (density ε v : ℂ) * f v * Complex.exp (k*v)

theorem gaussian_envelope {ε : ℝ} (he : 0<ε) (b : ℝ) :
    Integrable (fun v : ℝ => density ε v * Real.exp (b*|v|)) := by
  apply ((integrable_exp_neg_mul_sq (show 0<1/(2*ε) by positivity)).const_mul (Real.exp (ε*b^2/2))).mono' (by unfold density; fun_prop)
  filter_upwards with v
  simp only [density,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),← Real.exp_add,Real.exp_le_exp]
  field_simp [he]
  nlinarith [sq_nonneg (|v|-ε*b),sq_abs v]

theorem line_integrable {ε : ℝ} (he : 0<ε) {f : ℝ → ℂ} (hm : Measurable f)
    {C b : ℝ} (hf : ∀ v, ‖f v‖ ≤ C*Real.exp (b*|v|)) (k : ℂ) :
    Integrable (fun v : ℝ => (density ε v : ℂ) * f v * Complex.exp (k*v)) := by
  apply ((gaussian_envelope he (b+‖k‖)).const_mul C).mono' (by unfold density; fun_prop)
  filter_upwards with v
  have hh : k.re*v ≤ ‖k‖*|v| := (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact Complex.abs_re_le_norm k)
  simp only [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<density ε v from Real.exp_pos _),Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
  calc
    _ ≤ (density ε v * (C*Real.exp (b*|v|))) * Real.exp (‖k‖*|v|) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hf v) (Real.exp_nonneg _)) (Real.exp_le_exp.mpr hh)
        (Real.exp_nonneg _) (mul_nonneg (Real.exp_nonneg _) ((norm_nonneg _).trans (hf v)))
    _ = _ := by rw [add_mul, Real.exp_add]; ring

theorem line_entire {ε : ℝ} (he : 0<ε) {f : ℝ → ℂ} (hm : Measurable f)
    {C b : ℝ} (hf : ∀ v, ‖f v‖ ≤ C*Real.exp (b*|v|)) : Differentiable ℂ (lineIntegral ε f) := by
  intro z
  let F (k : ℂ) (v : ℝ) := (density ε v : ℂ) * f v * Complex.exp (k*v)
  let D (k : ℂ) (v : ℝ) := F k v * v
  have hc : 0 ≤ C := by simpa using (norm_nonneg _).trans (hf 0)
  let a := b+‖z‖+2
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z zero_lt_one)
    (F := F) (F' := D) (bound := fun v => C*(density ε v*Real.exp (a*|v|))) _ (line_integrable he hm hf z) _ _ ((gaussian_envelope he a).const_mul C) _).2.differentiableAt
  · exact .of_forall (fun k => (line_integrable he hm hf k).1)
  · unfold D F density; fun_prop
  · filter_upwards with v
    intro k hk
    have hkr : ‖k‖ ≤ ‖z‖+1 := by
      have hm' : ‖k-z‖ < 1 := by simpa only [Metric.mem_ball,dist_eq_norm] using hk
      have h' := norm_add_le (k-z) z
      rw [sub_add_cancel] at h'; linarith
    have ha : k.re*v ≤ (‖z‖+1)*|v| := (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact (Complex.abs_re_le_norm k).trans hkr)
    simp only [D,F,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<density ε v from Real.exp_pos _),Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    calc
      _ ≤ density ε v * (C * Real.exp (b*|v|)) * Real.exp ((‖z‖+1)*|v|) * Real.exp |v| := by
        have hd : 0 ≤ density ε v := (Real.exp_pos _).le
        gcongr
        · exact hf v
        · linarith [Real.add_one_le_exp |v|]
      _ = _ := by dsimp [a]; rw [show (b+‖z‖+2)*|v| = b*|v|+(‖z‖+1)*|v|+|v| by ring,Real.exp_add,Real.exp_add]; ring
  · filter_upwards with v
    intro k _
    have h := (((hasDerivAt_id' k).mul_const (v:ℂ)).cexp).const_mul ((density ε v:ℂ)*f v)
    convert h using 1
    unfold D F
    ring

end Newman

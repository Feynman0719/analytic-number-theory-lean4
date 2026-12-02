import Mixed
import Mathlib.Analysis.Complex.Hadamard
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Filter MeasureTheory Set
open scoped Topology Interval
namespace Gabriel
def half : Set ℂ := {s | 0 < s.re}
theorem open_half : IsOpen half := isOpen_re_gt 0
def shift (z : ℂ) (t : ℝ) := z+(t:ℂ)*I
@[simp] theorem shift_re (z : ℂ) (t : ℝ) : (shift z t).re = z.re := by simp [shift]
theorem shift_line (z : ℂ) (t : ℝ) : shift z t = Fourth.line z.re (t+z.im) := by
  apply Complex.ext <;> simp [shift,Fourth.line,add_comm]
def integrand (f : ℂ → ℂ) (a : ℝ → ℂ) (b : ℝ → ℝ) (l d z : ℂ) (t : ℝ) :=
  f (shift z t)*a t*cexp ((l*z+d)*(b t:ℂ))
set_option maxHeartbeats 900000 in
theorem family_diff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f half)
    {a : ℝ → ℂ} {b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (l d : ℂ) (H V : ℝ) {z : ℂ} (hz : z ∈ half) :
    DifferentiableAt ℂ (fun w => ∫ t in H..V,integrand f a b l d w t) z := by
  let U := half ×ˢ [[H,V]]
  have arg : Continuous (fun k : ℂ × ℝ => shift k.1 k.2) := by dsimp [shift]; fun_prop
  have maps : MapsTo (fun k : ℂ × ℝ => shift k.1 k.2) U half := fun k h => by
    change 0<(shift k.1 k.2).re; rw [shift_re]; exact h.1
  have cf := hf.continuousOn.comp arg.continuousOn maps
  have cd := (hf.analyticOnNhd open_half).deriv.continuousOn.comp arg.continuousOn maps
  let val := integrand f a b l d
  let dv (w : ℂ) (t : ℝ) := deriv f (shift w t)*a t*cexp ((l*w+d)*(b t:ℂ)) +
      f (shift w t)*a t*(cexp ((l*w+d)*(b t:ℂ))*(l*(b t:ℂ)))
  have ca : Continuous (fun k : ℂ × ℝ => a k.2) := ha.comp continuous_snd
  have cb : Continuous (fun k : ℂ × ℝ => (b k.2:ℂ)) := Complex.continuous_ofReal.comp (hb.comp continuous_snd)
  have ce : Continuous (fun k : ℂ × ℝ => cexp ((l*k.1+d)*(b k.2:ℂ))) := by fun_prop
  have der (w : ℂ) (hw : w∈half) (t : ℝ) : HasDerivAt (fun v => val v t) (dv w t) w := by
    have hs : shift w t∈half := by change 0<(shift w t).re; rw [shift_re]; exact hw
    have hwf : HasDerivAt f (deriv f (shift w t)) (shift w t) := (hf.differentiableAt (open_half.mem_nhds hs)).hasDerivAt
    have dh : HasDerivAt (fun v => shift v t) 1 w := (hasDerivAt_id w).add_const _
    have df := hwf.comp w dh
    have de := (((((hasDerivAt_id w).const_mul l).add_const d).mul_const (b t:ℂ)).cexp)
    simpa [val,integrand,dv,shift,Function.comp_def,Pi.mul_def] using ((df.mul_const (a t)).mul de)
  apply (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (𝕜:=ℂ) (μ:=volume)
    (f:=val) (open_half.mem_nhds hz) ?_ ?_ ?_).differentiableAt
  · exact (cf.mul ca.continuousOn).mul ce.continuousOn
  · exact fun t _ w hw => (der w hw t).differentiableAt.differentiableWithinAt
  · have ch : ContinuousOn (fun k : ℂ × ℝ => dv k.1 k.2) U :=
      (((cd.mul ca.continuousOn).mul ce.continuousOn).add
        ((cf.mul ca.continuousOn).mul (ce.mul (continuous_const.mul cb)).continuousOn))
    apply ((ContinuousLinearMap.toSpanSingletonLIE ℂ ℂ).continuous.comp_continuousOn ch).congr
    intro k hk
    exact (der k.1 hk.1 k.2).hasFDerivAt.fderiv
end Gabriel

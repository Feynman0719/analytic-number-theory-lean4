import TailSymmetric
open MeasureTheory Set Real
open scoped FourierTransform
noncomputable section
namespace PrimeTail

def density (a t : ℝ) : ℝ := 2*a/(a^2+(2*π*t)^2)

theorem density_integrable {a : ℝ} (ha : 0 < a) : Integrable (density a) := by
  have hp : (2*π:ℝ) ≠ 0 := by positivity
  have hx : Integrable (fun t : ℝ => (1+(t/a)^2)⁻¹) := by
    simpa [div_eq_mul_inv,mul_comm] using integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero ha.ne')
  apply ((hx.comp_mul_left' hp).const_mul (2/a)).congr
  filter_upwards with t
  change 2/a * (1+(2*π*t/a)^2)⁻¹ = 2*a/(a^2+(2*π*t)^2)
  field_simp

theorem dual_test {w : ℝ → ℝ} (hw : Admissible w) {a : ℝ} (ha : 0 < a) (ha6 : a^2 ≤ 6)
    (h : ℝ) (mass H : List ℤ)
    (hs : ∀ y, |trigSum mass y 0| ≤ trigSum H y 0) :
    weighted mass (fun n => sym w (n*h)) 0 ≤
      J w / (2*a) * weighted H (fun n => green a (n*h)) 0 := by
  let v := 𝓕 (lift w)
  let d := fun t : ℝ => (density a t : ℂ)
  have hd : Integrable d := (density_integrable ha).ofReal
  have h1 := trig_pair (integrable_spectrum hw) h _ (fun n => inverse_cos_pair hw (n*h)) mass 0
  have hc (n : ℕ) : (∫ t, (Real.cos (2*π*t*(n*h)):ℂ)*d t) = (green a (n*h):ℂ) := by
    rw [cos_pair hd]
    change ((∫ t, wave _ t * (2*a/(a^2+(2*π*t)^2):ℝ)) +
      (∫ t, wave _ t * (2*a/(a^2+(2*π*t)^2):ℝ)))/2 = _
    rw [resolvent_pair ha,resolvent_pair ha]
    simp [green]
  have h2 := trig_pair hd h _ hc H 0
  let g := fun t : ℝ => trigSum H (2*π*t*h) 0 * density a t
  have hg : Integrable g := by simpa [g,d] using h2.1.re
  have hgval : ∫ t, g t = weighted H (fun n => green a (n*h)) 0 := by
    have e := congrArg Complex.re h2.2
    calc
      _ = ∫ t, RCLike.re ((trigSum H (2*π*t*h) 0:ℂ)*d t) := by simp [g,d]
      _ = _ := (integral_re h2.1).trans e
  have hb (t : ℝ) :
      ‖(trigSum mass (2*π*t*h) 0 : ℂ) * v t‖ ≤ J w / (2*a)*g t := by
    have hf := angular_bound hw (2*π*t)
    rw [← angular_rescale] at hf
    have hratio : J w / (6+(2*π*t)^2) ≤ J w / (a^2+(2*π*t)^2) :=
      div_le_div_of_nonneg_left (cost_nonneg hw) (by positivity) (by linarith)
    have hm := mul_le_mul (hs (2*π*t*h)) (hf.trans hratio) (norm_nonneg _) ((abs_nonneg _).trans (hs _))
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    apply hm.trans_eq
    dsimp [g,density]
    field_simp
  have main := integral_mono_of_nonneg (Filter.Eventually.of_forall (fun _ => norm_nonneg _))
    (hg.const_mul (J w/(2*a))) (Filter.Eventually.of_forall hb)
  have hnorm := (norm_integral_le_integral_norm _).trans main
  rw [h1.2,integral_const_mul,hgval,Complex.norm_real,Real.norm_eq_abs] at hnorm
  exact (le_abs_self _).trans hnorm
end PrimeTail

import TailPairing
import TailPoly
open MeasureTheory Set Real
open scoped FourierTransform
noncomputable section
namespace PrimeTail

theorem wave_sum (z t : ℝ) :
    wave z t + wave (-z) t = 2 * (Real.cos (2*π*t*z) : ℂ) := by
  unfold wave
  rw [show 2*π*t*(-z) = -(2*π*t*z) by ring]
  simp only [Complex.ofReal_neg,Complex.exp_mul_I,Complex.cos_neg,Complex.sin_neg,Complex.ofReal_cos]
  ring

theorem cos_pair {v : ℝ → ℂ} (hv : Integrable v) (z : ℝ) :
    (∫ t, (Real.cos (2*π*t*z) : ℂ)*v t) =
      ((∫ t, wave z t*v t)+(∫ t, wave (-z) t*v t))/2 := by
  rw [← integral_add (wave_integrable hv _) (wave_integrable hv _)]
  rw [← integral_div]
  apply integral_congr_ae
  filter_upwards with t
  rw [← add_mul,wave_sum]
  ring

def sym (w : ℝ → ℝ) (x : ℝ) : ℝ := (w x + w (-x))/2

theorem inverse_cos_pair {w : ℝ → ℝ} (hw : Admissible w) (z : ℝ) :
    (∫ t, (Real.cos (2*π*t*z):ℂ)*𝓕 (lift w) t) = (sym w z : ℂ) := by
  rw [cos_pair (integrable_spectrum hw),← inverse_pair,← inverse_pair,
    pointwise_inversion hw]
  simp [lift,sym]

noncomputable def weighted (cs : List ℤ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  match cs with
  | [] => 0
  | a::as => a*f n + weighted as f (n+1)

theorem trig_pair {v : ℝ → ℂ} (hv : Integrable v) (h : ℝ) (f : ℕ → ℝ)
    (he : ∀ n : ℕ, (∫ t, (Real.cos (2*π*t*(n*h)):ℂ)*v t) = (f n : ℂ))
    (cs : List ℤ) (n : ℕ) :
    Integrable (fun t => (trigSum cs (2*π*t*h) n : ℂ)*v t) ∧
    (∫ t, (trigSum cs (2*π*t*h) n : ℂ)*v t) = (weighted cs f n : ℂ) := by
  induction cs generalizing n with
  | nil => simp [trigSum,weighted]
  | cons c cs ih =>
    have harg (t : ℝ) : (n:ℝ)*(2*π*t*h) = 2*π*t*(n*h) := by ring
    have hcos : Integrable (fun t => (Real.cos (2*π*t*(n*h)):ℂ)*v t) := by
      apply hv.norm.mono' (by
        have hc : Continuous (fun t : ℝ => (Real.cos (2*π*t*(n*h)):ℂ)) := by fun_prop
        exact hc.aestronglyMeasurable.mul hv.aestronglyMeasurable)
      filter_upwards with t
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨neg_one_le_cos _,cos_le_one _⟩)
    have e : (fun t : ℝ => (trigSum (c::cs) (2*π*t*h) n : ℂ)*v t) =
        fun t => (c:ℂ)*((Real.cos (2*π*t*(n*h)):ℂ)*v t) +
          (trigSum cs (2*π*t*h) (n+1):ℂ)*v t := by
      funext t
      simp only [trigSum,harg,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast]
      ring
    rw [e]
    simp only [weighted,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_intCast]
    exact ⟨(hcos.const_mul _).add (ih (n+1)).1, by
      rw [integral_add (hcos.const_mul _) (ih (n+1)).1, integral_const_mul,he,(ih (n+1)).2]⟩

end PrimeTail

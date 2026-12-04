import Mass
import Mathlib.Analysis.Fourier.Inversion
open Real MeasureTheory Set FourierTransform
noncomputable section
namespace SplineGap

theorem splineWindow (n : ℕ) (x : ℝ) : spline (n+1) x =
    ∫ t in x-1/2..x+1/2, spline n t := by
  rw [intervalIntegral.integral_of_le (by linarith),←integral_Icc_eq_integral_Ioc,
      ←integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  change spline n t * box (x-t) = _
  have he : x-t ∈ Icc (-(1/2)) (1/2:ℝ) ↔ t ∈ Icc (x-1/2) (x+1/2) := by
    simp only [mem_Icc]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
  by_cases ht : t ∈ Icc (x-1/2) (x+1/2)
  · simp only [box,indicator_of_mem (he.mpr ht),mul_one,indicator_of_mem ht]
  · simp only [box,indicator_of_notMem (he.not.mpr ht),mul_zero,indicator_of_notMem ht]

theorem splineContinuous (n : ℕ) : Continuous (spline (n+1)) := by
  let A := fun x : ℝ => ∫ t in (0:ℝ)..x, spline n t
  have hA : Continuous A := intervalIntegral.continuous_primitive
    (fun _ _ => (splineIntegrable n).intervalIntegrable) 0
  have he : spline (n+1) = fun x => A (x+1/2) - A (x-1/2) := by
    ext x
    rw [splineWindow]
    exact (intervalIntegral.integral_interval_sub_left (splineIntegrable n).intervalIntegrable
      (splineIntegrable n).intervalIntegrable).symm
  rw [he]
  exact (hA.comp (continuous_id.add continuous_const)).sub (hA.comp (continuous_id.sub continuous_const))
theorem W_continuous : Continuous W := by
  have h (l : List (ℤ × ℤ)) : Continuous (fun t => (l.map (fun a => weight a t)).sum) := by
    induction l with
    | nil => exact continuous_const
    | cons a l ih =>
      exact (continuous_const.mul ((splineContinuous 12).comp
        ((continuous_const.mul continuous_id).sub continuous_const))).add ih
  exact h terms

theorem splineEven (n : ℕ) (x : ℝ) : spline n (-x) = spline n x := by
  induction n generalizing x with
  | zero =>
    have he : -x ∈ Icc (-(1/2)) (1/2:ℝ) ↔ x ∈ Icc (-(1/2)) (1/2:ℝ) := by
      simp only [mem_Icc]; constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
    by_cases h : x ∈ Icc (-(1/2)) (1/2:ℝ)
    · simp only [spline,box,indicator_of_mem h,indicator_of_mem (he.mpr h)]
    · simp only [spline,box,indicator_of_notMem h,indicator_of_notMem (he.not.mpr h)]
  | succ n ih =>
    rw [splineWindow,splineWindow,show -x-1/2 = -(x+1/2) by ring,
      show -x+1/2 = -(x-1/2) by ring,←intervalIntegral.integral_comp_neg]
    simp_rw [ih]
theorem W_even (t : ℝ) : W (-t) = W t := by
  have hw (j b : ℤ) : weight (j,b) (-t) = weight (-j,b) t := by
    simp only [weight,shift,Int.cast_neg]
    rw [show 28*(-t)-(j:ℝ) = -(28*t-(-(j:ℝ))) by ring,splineEven]
  unfold W terms
  generalize digits.zipIdx = l
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨v,i⟩ := a
    by_cases h : i = 0
    · simp only [List.flatMap_cons,h,reduceIte,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,ih]
      rw [hw,neg_zero]
    · simp only [List.flatMap_cons,h,reduceIte,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,ih]
      rw [hw,hw,neg_neg,add_left_comm]


theorem inverseFourier (y : ℝ) : 𝓕⁻ (fun x => (W x:ℂ)) y = (F y:ℂ) := by
  have e := momentFourier W (2*π*y)
  rw [show -(2*π*y)/(2*π) = -y by field_simp] at e
  rw [Real.fourierInv_eq_fourier_neg,←e]
  apply Complex.ext
  · rw [Complex.ofReal_re]
    change RCLike.re (∫ x, phase (2*π*y) x * (W x:ℂ)) = _
    rw [←integral_re (momentIntegrable W W_integrable (2*π*y))]
    apply integral_congr_ae
    filter_upwards with x
    change (phase (2*π*y) x * (W x:ℂ)).re = _
    simp only [phase,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
      Complex.exp_ofReal_mul_I_re]
    ring
  · rw [Complex.ofReal_im]
    change RCLike.im (∫ x, phase (2*π*y) x * (W x:ℂ)) = _
    rw [←integral_im (momentIntegrable W W_integrable (2*π*y))]
    let g := fun x : ℝ => (phase (2*π*y) x * (W x:ℂ)).im
    change ∫ x, g x = 0
    have ho (x : ℝ) : g (-x) = -g x := by
      simp only [g,phase,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,mul_zero,zero_add,
        Complex.exp_ofReal_mul_I_im,W_even,mul_neg,sin_neg,neg_mul]
    have hn := integral_neg_eq_self g (μ := volume)
    simp_rw [ho,integral_neg] at hn
    linarith
theorem forwardOfInverse {w g : ℝ → ℂ} (hw : Integrable w) (hg : Integrable g)
    (hc : Continuous w) (he : 𝓕⁻ w = g) (t : ℝ) : 𝓕 g t = w t := by
  subst g
  have h : (fun t : ℝ => (𝓕⁻ w) (-t)) = 𝓕 w := by
    ext x
    rw [Real.fourierInv_eq_fourier_neg,neg_neg]
  exact hw.fourier_fourierInv_eq (h ▸ (show Integrable (fun t : ℝ => (𝓕⁻ w) (-t)) from hg.comp_neg)) hc.continuousAt
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2000000 in
theorem forwardFourier (t : ℝ) : 𝓕 (fun y => (F y:ℂ)) t = (W t:ℂ) :=
  forwardOfInverse (w := fun x => (W x:ℂ)) (g := fun x => (F x:ℂ))
    W_integrable.ofReal F_integrable.ofReal (Complex.continuous_ofReal.comp W_continuous)
    (funext inverseFourier) t
end SplineGap

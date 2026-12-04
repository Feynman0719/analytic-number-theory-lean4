import FourierResult
open Real MeasureTheory Set Filter FourierTransform
open scoped Topology RealInnerProductSpace
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
namespace SplineGap.Dual
private def gaussian (a t : ℝ) : ℝ := exp (-a⁻¹*t^2)
private theorem gaussianLimit {f : ℝ → ℂ} (hi : Integrable f) (hc : ContinuousAt f 0) :
    Tendsto (fun a : ℝ => ∫ t, (gaussian a t:ℂ) * (𝓕 f t)) atTop (𝓝 (f 0)) := by
  apply (Real.tendsto_integral_gaussian_smul' hi hc).congr'
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with a ha
  change 0 < a at ha
  let g := fun w : ℝ => Complex.exp (-(a⁻¹:ℂ)*‖w‖^2)
  have hg : Integrable g := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ℝ) (b := (a⁻¹:ℂ)) (by simpa [← Complex.ofReal_inv] using (inv_pos.mpr ha : 0 < a⁻¹)) 0 0
    simpa [g] using h
  have swap : (∫ t, (𝓕 g t) • f t) = ∫ t, g t • (𝓕 f t) := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hg hi)
  calc
    _ = ∫ t, (𝓕 g t) • f t := by
      apply integral_congr_ae
      filter_upwards with t
      rw [show 𝓕 g t = _ from fourier_gaussian_innerProductSpace
        (b := (a⁻¹:ℂ)) (by simpa [← Complex.ofReal_inv] using (inv_pos.mpr ha : 0 < a⁻¹)) t]
      simp
      ring_nf
      simp
    _ = _ := swap.trans (by
      apply integral_congr_ae
      filter_upwards with t
      simp [g,gaussian,smul_eq_mul,Real.norm_eq_abs,← Complex.ofReal_pow,sq_abs])

private theorem hatBound {g : ℝ → ℝ} (t : ℝ) :
    ‖𝓕 (fun x => (g x:ℂ)) t‖ ≤ mass g := by
  simpa [mass,Real.norm_eq_abs] using Real.norm_fourier_le_integral_norm (fun x => (g x:ℂ)) t
private theorem gaussWeighted {g : ℝ → ℝ} (h : Admissible g) {a : ℝ} (ha : 0<a) :
    Integrable (fun t : ℝ => (gaussian a t:ℂ) * 𝓕 (fun x => (g x:ℂ)) t) := by
  have hc : Continuous (𝓕 (fun x => (g x:ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h.intg.ofReal
  apply ((integrable_exp_neg_mul_sq (inv_pos.mpr ha)).ofReal (𝕜 := ℂ)).mul_bdd
    hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => hatBound t)
def kernel (q : ℝ → ℝ) (x : ℝ) : ℝ := (𝓕 (fun t => (q t:ℂ)) x).re

private theorem hat_integral {g q : ℝ → ℝ} (hg : Admissible g) (hq : Integrable q) :
    Integrable (fun t => q t * hat g t) := by
  apply hq.mul_bdd
  · exact (Complex.continuous_re.comp (VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ hg.intg.ofReal)).aestronglyMeasurable
  · exact Eventually.of_forall (fun t => (Complex.abs_re_le_norm _).trans (hatBound t))

theorem pairing {g q : ℝ → ℝ} (hg : Admissible g) (hq : Integrable q) :
    ∫ t, q t * hat g t = ∫ x, g x * kernel q x := by
  have aux {v w : ℝ → ℝ} (hv : Integrable v) (hw : Integrable w) :
      Integrable (fun t => (v t:ℂ) * 𝓕 (fun y => (w y:ℂ)) t) := by
    apply hv.ofReal.mul_bdd
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (innerSL ℝ).continuous₂ hw.ofReal).aestronglyMeasurable
      (Eventually.of_forall fun t => hatBound t)
  let v : ℝ → ℂ := fun t => (q t:ℂ)
  let w : ℝ → ℂ := fun t => (g t:ℂ)
  have hv : Integrable v := hq.ofReal
  have hw : Integrable w := hg.intg.ofReal
  have swap : (∫ t, (𝓕 v t) • w t) = ∫ t, v t • (𝓕 w t) := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hv hw)
  have eq : (∫ t, (q t:ℂ) * 𝓕 (fun y => (g y:ℂ)) t) =
      ∫ x, (g x:ℂ) * 𝓕 (fun t => (q t:ℂ)) x := by
    simpa only [smul_eq_mul,v,w,mul_comm] using swap.symm
  have re := congrArg Complex.re eq
  simp only [←RCLike.re_eq_complex_re] at re
  rw [←integral_re (aux hq hg.intg),←integral_re (aux hg.intg hq)] at re
  simpa [kernel,hat,Complex.mul_re,RCLike.re_eq_complex_re] using re

theorem dualInequality {g q : ℝ → ℝ} (hg : Admissible g) (hq : Integrable q)
    (box : ∀ᵐ t, if t ∈ outside then -3 ≤ q t ∧ q t ≤ 1 else q t = 1) :
    g 0 - 4*penalty g ≤ ∫ t, g t * kernel q t := by
  let f := fun t => q t * hat g t
  have hf : Integrable f := hat_integral hg hq
  let tr := outside.indicator (fun t => max (hat g t) 0)
  have hs : MeasurableSet outside := (isOpen_lt continuous_const continuous_abs).measurableSet
  have ht : Integrable tr := (integrable_indicator_iff hs).2 hg.tail
  have ht' : ∫ t, tr t = penalty g := integral_indicator hs
  have gpos (a t : ℝ) (ha : 0<a) : 0 ≤ gaussian a t ∧ gaussian a t ≤ 1 :=
    ⟨(exp_pos _).le,exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr ha.le)) (sq_nonneg _))⟩
  have weighted (a : ℝ) (ha : 0<a) : Integrable (fun t => gaussian a t * f t) :=
    hf.bdd_mul (by fun_prop [gaussian]) (Eventually.of_forall (fun t => by
      rw [Real.norm_eq_abs,abs_of_nonneg (gpos a t ha).1]; exact (gpos a t ha).2))
  have lim : Tendsto (fun a : ℝ => ∫ t, gaussian a t * f t) atTop (𝓝 (∫ t, f t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t => |f t|)
    · filter_upwards [Ioi_mem_atTop (0:ℝ)] with a ha using (weighted a ha).aestronglyMeasurable
    · filter_upwards [Ioi_mem_atTop (0:ℝ)] with a ha
      exact Eventually.of_forall (fun t => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (gpos a t ha).1]
        simpa using mul_le_mul_of_nonneg_right (gpos a t ha).2 (abs_nonneg (f t)))
    · exact hf.abs
    · filter_upwards with t
      have e := (tendsto_inv_atTop_zero.neg.mul_const (t^2)).rexp
      simpa [gaussian] using e.mul_const (f t)
  have hl := Complex.continuous_re.continuousAt.tendsto.comp
    (gaussianLimit hg.intg.ofReal (Complex.continuous_ofReal.comp hg.cont).continuousAt)
  have hh : g 0 ≤ (∫ t, f t) + 4*penalty g := by
    apply le_of_tendsto_of_tendsto hl (lim.add_const _) 
    filter_upwards [Ioi_mem_atTop (0:ℝ)] with a ha
    change RCLike.re (∫ t, (gaussian a t:ℂ) * 𝓕 (fun x => (g x:ℂ)) t) ≤ _
    rw [←integral_re (gaussWeighted hg ha)]
    rw [←ht',←integral_const_mul,←integral_add (weighted a ha) (ht.const_mul 4)]
    apply integral_mono_ae (gaussWeighted hg ha).re ((weighted a ha).add (ht.const_mul 4))
    filter_upwards [box] with t hb
    change ((gaussian a t:ℂ)*_).re ≤ gaussian a t * f t + 4*tr t
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    change gaussian a t * hat g t ≤ _
    by_cases h : t ∈ outside
    · simp only [h,ite_true] at hb
      have h' : hat g t - f t ≤ 4*max (hat g t) 0 := by
        dsimp [f]; rcases le_total 0 (hat g t) with hp | hp
        · rw [max_eq_left hp]; nlinarith only [mul_le_mul_of_nonneg_right hb.1 hp]
        · rw [max_eq_right hp]; nlinarith only [mul_le_mul_of_nonpos_right hb.2 hp]
      rw [show tr t = max (hat g t) 0 from indicator_of_mem h _]
      have z := mul_le_mul_of_nonneg_left h' (gpos a t ha).1
      nlinarith only [z,mul_le_mul_of_nonneg_right (gpos a t ha).2 (le_max_right (hat g t) 0)]
    · simp only [h,ite_false] at hb
      simp [f,tr,h,hb]
  rw [←pairing hg hq]
  linarith

theorem globalLower {q : ℝ → ℝ} {B r : ℝ} (hq : Integrable q)
    (box : ∀ᵐ t, if t ∈ outside then -3 ≤ q t ∧ q t ≤ 1 else q t = 1)
    (hb : ∀ x, |kernel q x| ≤ B) (hr : 0 < r) (hBr : B < 1/r) :
    r < 1/Cplus4 := by
  have hc : Cplus4 ≤ B := by
    apply csSup_le ratiosNonempty
    rintro _ ⟨g,hg,rfl⟩
    apply (div_le_iff₀ hg.mass_pos).2
    apply (dualInequality hg hq box).trans
    rw [←pairing hg hq,pairing hg hq]
    have hi : Integrable (fun x => g x * kernel q x) := by
      apply hg.intg.mul_bdd
      · exact (Complex.continuous_re.comp (VectorFourier.fourierIntegral_continuous
          Real.continuous_fourierChar (innerSL ℝ).continuous₂ hq.ofReal)).aestronglyMeasurable
      · exact Eventually.of_forall (fun x => hb x)
    calc
      _ ≤ ∫ x, B * |g x| := by
        apply integral_mono hi (hg.intg.abs.const_mul B)
        intro x
        exact (le_abs_self _).trans (by dsimp; rw [abs_mul,mul_comm B]; exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg _))
      _ = _ := integral_const_mul _ _
  have hp := (div_pos certifiedK.2 massPositive).trans_le (le_csSup ratiosBounded witnessMember)
  change 0 < Cplus4 at hp
  exact (lt_div_iff₀ hp).2 (by simpa only [mul_comm] using (lt_div_iff₀ hr).mp (hc.trans_lt hBr))
end SplineGap.Dual

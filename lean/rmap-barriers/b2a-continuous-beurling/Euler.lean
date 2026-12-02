import Band
import PrimePowers
import Generated
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
noncomputable section
open MeasureTheory Set Complex
namespace B2
def F (s : ℂ) := (s-(beta:ℂ))/(s-1)
private def integrand (s : ℂ) (t u : ℝ) := Complex.exp (((u:ℂ)-s)*t)
private lemma double_int {s : ℂ} (hs : 1<s.re) :
    Integrable (Function.uncurry (integrand s)) (ray.prod band) := by
  have hb : IsFiniteMeasure band := by unfold band; infer_instance
  have h := (integrableOn_exp_mul_Ioi (by linarith : 1-s.re<0) 0).mul_prod (integrable_const (μ:=band) (1:ℝ))
  apply h.mono' (by unfold Function.uncurry integrand; fun_prop)
  have ht : ∀ᵐ z ∂ray.prod band, z.1 ∈ Ioi (0:ℝ) :=
    Measure.quasiMeasurePreserving_fst.tendsto_ae (ae_restrict_mem measurableSet_Ioi)
  have hu : ∀ᵐ z ∂ray.prod band, z.2 ∈ Ioc beta 1 :=
    Measure.quasiMeasurePreserving_snd.tendsto_ae (ae_restrict_mem measurableSet_Ioc)
  filter_upwards [ht,hu] with z hz hz'
  simp only [Function.uncurry,integrand,Complex.norm_exp,Complex.mul_re,Complex.sub_re,
    Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,mul_one,Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_right hz'.2 _) (le_of_lt hz)
private lemma section_eq (s : ℂ) {t : ℝ} (ht : 0<t) :
    ENNReal.toReal (ENNReal.ofReal (q t)) • kernel s t = ∫ u, integrand s t u ∂band := by
  rw [ENNReal.toReal_ofReal (q_positive ht.le),Complex.real_smul,q_as_integral ht,
    ← integral_complex_ofReal,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  rw [Complex.ofReal_exp,kernel,← Complex.exp_add]
  unfold integrand; push_cast; ring_nf
lemma powers_int {s : ℂ} (hs : 1<s.re) : Integrable (kernel s) (powers prime) := by
  rw [powers_eq,density,integrable_withDensity_iff_integrable_smul₀' q_meas.ennreal_ofReal.aemeasurable (by simp)]
  apply (double_int hs).integral_prod_left.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
  exact (section_eq _ ht).symm
private lemma log_band {s : ℂ} (hs : 1<s.re) :
    ∫ u, (s-(u:ℂ))⁻¹ ∂band = Complex.log (s-beta)-Complex.log (s-1) := by
  have hp {u : ℝ} (hu : u ∈ uIcc beta 1) : 0 < (s-u).re := by
    rw [uIcc_of_le beta_le] at hu
    simp only [Complex.sub_re,Complex.ofReal_re]; linarith [hu.2]
  have hd (u : ℝ) (hu : u ∈ uIcc beta 1) :
      HasDerivAt (fun v : ℝ ↦ -Complex.log (s-v)) (s-u)⁻¹ u := by
    have h := ((Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (.inl (hp hu)))).comp
      (u:ℂ) ((hasDerivAt_const (u:ℂ) s).sub (hasDerivAt_id (u:ℂ)))).neg.comp_ofReal
    simpa [Function.comp_def] using h
  have hcont : ContinuousOn (fun u : ℝ ↦ (s-(u:ℂ))⁻¹) (uIcc beta 1) :=
    (continuous_const.sub Complex.continuous_ofReal).continuousOn.inv₀ (fun u hu h ↦ by have hp' := hp hu; change s - (u:ℂ) = 0 at h; rw [h] at hp'; exact (lt_irrefl _ hp'))
  rw [← intervalIntegral.integral_of_le beta_le,intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable]
  push_cast; abel
theorem euler_eval {s : ℂ} (hs : 1<s.re) : Complex.exp (lap (powers prime) s) = F s := by
  have he : lap (powers prime) s = Complex.log (s-beta)-Complex.log (s-1) := by
    rw [lap,powers_eq,density,integral_withDensity_eq_integral_toReal_smul q_meas.ennreal_ofReal (by simp)]
    calc
      _ = ∫ t, ∫ u, integrand s t u ∂band ∂ray := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))] with t ht
        exact section_eq s ht
      _ = ∫ u, ∫ t, integrand s t u ∂ray ∂band := integral_integral_swap (double_int hs)
      _ = ∫ u, (s-(u:ℂ))⁻¹ ∂band := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=beta) (b:=(1:ℝ)))] with u hu
        unfold integrand
        rw [integral_exp_mul_complex_Ioi (by simp; linarith [hu.2] : ((u:ℂ)-s).re<0)]
        simp; rw [neg_div,one_div,← inv_neg,neg_sub]
      _ = _ := log_band hs
  have hne (u : ℝ) (hu : u≤1) : s-(u:ℂ) ≠ 0 := by
    intro h; have := congrArg Complex.re (sub_eq_zero.mp h); simp at this; linarith
  rw [he,Complex.exp_sub,Complex.exp_log (hne _ beta_le), Complex.exp_log (by simpa using hne 1 le_rfl)]
  rfl
end B2

import Extremum
open Real FourierTransform MeasureTheory Set Filter
noncomputable section
namespace CMQR
def penalty (k : ℝ) (f : ℝ → ℂ) (t : ℝ) :=
  (max (-(𝓕 f t).re) 0 + k*max (𝓕 f t).re 0)*weight t

theorem negativeIntegrable {f : ℝ → ℂ} (hf : Admissible f) :
    IntegrableOn (fun t => (𝓕 f t).re * weight t) (Iic 0) := by
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
    Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf.intg
  have hq : IntegrableOn weight (Iic 0) := integrableOn_exp_mul_Iic pi_pos _
  have h := hq.mul_bdd (Complex.continuous_re.comp hc).aestronglyMeasurable
    (Eventually.of_forall fun t => (Complex.abs_re_le_norm (𝓕 f t)).trans (Real.norm_fourier_le_integral_norm f t))
  simpa only [IntegrableOn,Function.comp_apply,mul_comm] using h

theorem gainIntegrableIff (k : ℝ) {f : ℝ → ℂ} (hf : Admissible f) :
    Integrable (gain k f) ↔ IntegrableOn (penalty k f) (Ioi 0) := by
  have left : IntegrableOn (gain k f) (Iic 0) := by
    apply (negativeIntegrable hf).congr_fun _ measurableSet_Iic
    intro t ht; simp [gain,mem_Iic.mp ht]
  have right : IntegrableOn (gain k f) (Ioi 0) ↔ IntegrableOn (penalty k f) (Ioi 0) := by
    have h : Set.EqOn (gain k f) (fun t => -(penalty k f t)) (Ioi 0) := by
      intro t ht; simp [gain,penalty,not_le.mpr (mem_Ioi.mp ht)]; ring
    rw [integrableOn_congr_fun h measurableSet_Ioi]; exact integrable_neg_iff
  rw [←right]
  constructor
  · exact fun h => h.integrableOn
  · intro h; simpa using left.union h

theorem gainSplit (k : ℝ) (f : ℝ → ℂ) (hi : Integrable (gain k f)) :
    (∫ t, gain k f t) = (∫ t in Iic 0, (𝓕 f t).re*weight t) -
      ∫ t in Ioi 0, penalty k f t := by
  rw [←integral_add_compl (measurableSet_Iic (a:=(0:ℝ))) hi,compl_Iic]
  have a : (∫ t in Iic 0, gain k f t) = ∫ t in Iic 0, (𝓕 f t).re*weight t := by
    apply setIntegral_congr_fun measurableSet_Iic; intro t ht; simp [gain,mem_Iic.mp ht]
  have b : (∫ t in Ioi 0, gain k f t) = ∫ t in Ioi 0, -(penalty k f t) := by
    apply setIntegral_congr_fun measurableSet_Ioi; intro t ht; simp [gain,penalty,not_le.mpr (mem_Ioi.mp ht)]; ring
  rw [a,b,integral_neg,sub_eq_add_neg]
end CMQR

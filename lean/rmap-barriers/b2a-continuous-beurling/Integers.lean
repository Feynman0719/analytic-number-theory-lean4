import Euler
import Uniqueness
noncomputable section
open MeasureTheory Set Complex
namespace B2
def referenceMeasure : Measure ℝ := Measure.dirac 0 + density (fun t ↦ Real.exp t / 4)
def integers := generated (powers prime)
instance : SFinite (powers prime) := by rw [powers_eq,density]; infer_instance
private lemma ref_weight (s : ℂ) (t : ℝ) :
    (ENNReal.ofReal (Real.exp t/4)).toReal • kernel s t =
    Complex.exp ((1-s)*t) / 4 := by
  rw [ENNReal.toReal_ofReal (by positivity),Complex.real_smul,kernel]; push_cast
  rw [show Complex.exp (t:ℂ)/4 * Complex.exp (-s*t) = (Complex.exp t * Complex.exp (-s*t))/4 by ring,
    ← Complex.exp_add]
  congr 2; ring
private lemma ref_part_int {s : ℂ} (hs : 1<s.re) :
    Integrable (kernel s) (density fun t ↦ Real.exp t/4) := by
  rw [density,integrable_withDensity_iff_integrable_smul₀' (by fun_prop) (by simp)]
  simp_rw [ref_weight]
  exact (integrableOn_exp_mul_complex_Ioi (a:=1-s) (by simp; linarith) 0).div_const _
lemma ref_int {s : ℂ} (hs : 1<s.re) : Integrable (kernel s) referenceMeasure :=
  (integrable_dirac (by simp)).add_measure (ref_part_int hs)
lemma ref_lap {s : ℂ} (hs : 1<s.re) : lap referenceMeasure s = F s := by
  rw [lap,referenceMeasure,integral_add_measure (integrable_dirac (by simp)) (ref_part_int hs),
    integral_dirac, density, integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp_rw [ref_weight]
  rw [integral_div,integral_exp_mul_complex_Ioi (by simp; linarith : (1-s).re<0)]
  have hn : s-1≠0 := by intro h; rw [sub_eq_zero.mp h] at hs; norm_num at hs
  simp [kernel,F,beta]
  have hn' : 1-s≠0 := sub_ne_zero.mpr (sub_ne_zero.mp hn).symm
  field_simp [hn,hn']; ring
theorem integers_eq : integers = referenceMeasure := by
  apply lap_unique (generated_int (powers_int (by norm_num))) (ref_int (by norm_num))
  intro s hs
  rw [generated_lap (powers_int hs),euler_eval hs,ref_lap hs]
/-- Generalized integer counting in multiplicative coordinates. -/
def N (x : ℝ) := ((integers.map Real.exp) (Icc 1 x)).toReal
theorem count_exact {x : ℝ} (hx : 1≤x) : N x = x/4+3/4 := by
  have hx0 : 0<x := by linarith
  have hl : 0 ≤ Real.log x := Real.log_nonneg hx
  have hpre : Real.exp ⁻¹' Icc 1 x = Icc 0 (Real.log x) := by
    ext t
    simp [← Real.le_log_iff_exp_le hx0]
  rw [N,integers_eq,Measure.map_apply Real.measurable_exp measurableSet_Icc,hpre,referenceMeasure,
    add_apply,Measure.dirac_apply' _ measurableSet_Icc,Set.indicator_of_mem (by exact ⟨le_rfl,hl⟩ : (0:ℝ) ∈ Icc 0 (Real.log x))]
  rw [density,withDensity_apply _ measurableSet_Icc,Measure.restrict_restrict measurableSet_Icc]
  have he : Icc (0:ℝ) (Real.log x) ∩ Ioi 0 = Ioc 0 (Real.log x) := by ext; simp; grind
  rw [he,← ofReal_integral_eq_lintegral_ofReal (f:=fun t ↦ Real.exp t/4)
    ((by fun_prop : Continuous (fun t : ℝ ↦ Real.exp t/4)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
    (ae_of_all _ (fun _ ↦ by positivity)),← intervalIntegral.integral_of_le hl,
    intervalIntegral.integral_div,integral_exp,Real.exp_log hx0,Real.exp_zero]
  simp [ENNReal.toReal_add, ENNReal.toReal_ofReal (by linarith : 0≤(x-1)/4)]
  ring
end B2

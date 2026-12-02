import Integers
import Mathlib.Analysis.Meromorphic.Basic
noncomputable section
open MeasureTheory Set Complex
open scoped Topology
namespace B2
/-- Push a measure from log size to size. -/
def sizes (μ : Measure ℝ) := μ.map Real.exp
def mellinWeight (s : ℂ) (x : ℝ) := kernel s (Real.log x)
lemma mellinWeight_eq {x : ℝ} (hx : 0<x) (s : ℂ) :
    mellinWeight s x = (x:ℂ)^(-s) := by
  rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'), ← Complex.ofReal_log hx.le]
  unfold mellinWeight kernel; congr 1; ring
private lemma mw_meas (s : ℂ) : Measurable (mellinWeight s) :=
  (kernel_cont s).measurable.comp Real.measurable_log
def mellin (μ : Measure ℝ) (s : ℂ) := ∫ x, mellinWeight s x ∂μ
lemma mellin_sizes (μ : Measure ℝ) (s : ℂ) : mellin (sizes μ) s = lap μ s := by
  unfold mellin sizes lap
  rw [integral_map Real.measurable_exp.aemeasurable (mw_meas s).aestronglyMeasurable]
  simp [mellinWeight,Real.log_exp]
private lemma int_sizes (μ : Measure ℝ) (s : ℂ) :
    Integrable (mellinWeight s) (sizes μ) ↔ Integrable (kernel s) μ := by
  rw [sizes,integrable_map_measure (mw_meas s).aestronglyMeasurable Real.measurable_exp.aemeasurable]
  simp only [Function.comp_def,mellinWeight,Real.log_exp]
def eulerTerm (πm : Measure ℝ) (s : ℂ) (k : ℕ) : ℂ :=
  (mellin (sizes πm) ((m k:ℂ)*s)) / (m k:ℂ)
private lemma step_kernel (k : ℕ) (s : ℂ) (t : ℝ) :
    kernel s (m k*t) = kernel ((m k:ℂ)*s) t := by unfold kernel; push_cast; ring_nf
theorem euler_terms {s : ℂ} (hs : 1 < s.re) :
    HasSum (eulerTerm prime s) (lap (powers prime) s) ∧
    ∀ k, Integrable (mellinWeight ((m k:ℂ)*s)) (sizes prime) := by
  let μ := fun k ↦ ENNReal.ofReal (m k)⁻¹ • prime.map (fun t ↦ m k*t)
  have hi : Integrable (kernel s) (Measure.sum μ) := powers_int hs
  constructor
  · apply (hasSum_integral_measure hi).congr_fun
    intro k
    rw [eulerTerm,mellin_sizes,integral_smul_measure,integral_map (by fun_prop) (kernel_cont s).aestronglyMeasurable]
    simp only [step_kernel,ENNReal.toReal_ofReal (inv_nonneg.mpr (m_pos k).le),Complex.real_smul,Complex.ofReal_inv,lap]
    ring
  · intro k
    have h := (integrable_sum_measure_iff.mp hi).1 k
    rw [int_sizes]
    dsimp only [μ] at h
    rw [integrable_smul_measure (by simp [m_pos]) ENNReal.ofReal_ne_top,
      integrable_map_measure (kernel_cont s).aestronglyMeasurable (by fun_prop)] at h
    simpa only [Function.comp_def,step_kernel] using h
lemma prime_locally_finite : IsLocallyFiniteMeasure prime := by
  constructor
  intro x
  refine ⟨Icc (x-1) (x+1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  rw [prime,density,withDensity_apply _ measurableSet_Icc]
  have hi : IntegrableOn p (Icc (x-1) (x+1)) ray := p_cont.integrableOn_Icc
  exact lt_of_le_of_lt (lintegral_mono fun t ↦ (show ENNReal.ofReal (p t) ≤ ‖p t‖ₑ by
    rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))) hi.2
lemma size_prime_atom (x : ℝ) : sizes prime {x} = 0 := by
  rw [sizes,Measure.map_apply Real.measurable_exp (measurableSet_singleton x)]
  by_cases hx : 0 < x
  · have he : Real.exp ⁻¹' {x} = {Real.log x} := by
      ext t; simp only [mem_preimage,mem_singleton_iff]
      rw [← Real.exp_injective.eq_iff (a:=t) (b:=Real.log x),Real.exp_log hx]
    rw [he,prime,density]
    exact withDensity_absolutelyContinuous ray _ (measure_singleton _)
  · have he : Real.exp ⁻¹' {x} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro t ht; exact hx ((show Real.exp t = x from ht) ▸ Real.exp_pos t)
    simp [he]
lemma size_prime_finite : IsLocallyFiniteMeasure (sizes prime) := by
  have := prime_locally_finite
  constructor
  intro x
  let R := max 2 (x+1)
  have hR : 0<R := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (le_max_left ..)
  refine ⟨Iio R, Iio_mem_nhds (lt_of_lt_of_le (by linarith : x<x+1) (le_max_right ..)), ?_⟩
  rw [sizes,Measure.map_apply Real.measurable_exp measurableSet_Iio]
  have hsupport : ∀ᵐ t ∂prime, 0<t :=
    (withDensity_absolutelyContinuous ray (fun t ↦ ENNReal.ofReal (p t))).ae_le (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
  apply lt_of_le_of_lt (measure_mono_ae (t := Icc 0 (Real.log R)) ?_) isCompact_Icc.measure_lt_top
  filter_upwards [hsupport] with t ht using fun hm ↦
    ⟨ht.le, (Real.le_log_iff_exp_le hR).mpr (le_of_lt hm)⟩

lemma count_mass {x : ℝ} (hx : 1 ≤ x) :
    (sizes integers) (Icc 1 x) = ENNReal.ofReal (x/4+3/4) := by
  have h := count_exact hx
  change ((sizes integers) (Icc 1 x)).toReal = _ at h
  rw [← h]
  apply (ENNReal.ofReal_toReal _).symm
  intro htop; rw [htop,ENNReal.toReal_top] at h; linarith

/-- All transforms and the count use the same density; integer generation is explicit. -/
theorem continuous_beurling_counterexample :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t ≥ 0, 0 < g t) ∧
      IsLocallyFiniteMeasure (density g) ∧
      let πm := density g
      let ν := sizes (generated (powers πm))
      (∀ x : ℝ, sizes πm {x} = 0) ∧ IsLocallyFiniteMeasure (sizes πm) ∧
      (∀ s : ℂ, 1 < s.re →
        Integrable (mellinWeight s) ν ∧ Integrable (kernel s) (powers πm) ∧
        (∀ k, Integrable (mellinWeight ((m k:ℂ)*s)) (sizes πm)) ∧
        Summable (fun k ↦ ‖eulerTerm πm s k‖) ∧
        mellin ν s = Complex.exp (∑' k, eulerTerm πm s k) ∧ mellin ν s = F s) ∧
      (∀ x : ℝ, 1 ≤ x → ν (Icc 1 x) = ENNReal.ofReal (x/4+3/4)) ∧
      (∀ z, MeromorphicAt F z) ∧ AnalyticAt ℂ F (3/4) ∧
      F (3/4) = 0 ∧ (1/2:ℝ) < (3/4:ℂ).re ∧ (3/4:ℂ).re < 1 := by
  refine ⟨p,p_cont,fun _ ht ↦ p_pos ht,prime_locally_finite,size_prime_atom,size_prime_finite,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    obtain ⟨he,hi⟩ := euler_terms hs
    have hg := generated_lap (powers_int hs)
    exact ⟨(int_sizes _ _).mpr (generated_int (μ:=powers prime) (powers_int hs)),powers_int hs,hi,he.summable.norm,
      (mellin_sizes _ s).trans (hg.trans (congrArg Complex.exp he.tsum_eq.symm)),
      (mellin_sizes _ s).trans (hg.trans (euler_eval hs))⟩
  · exact fun _ hx ↦ count_mass hx
  · intro z; unfold F; fun_prop
  · unfold F; fun_prop (disch := norm_num)
  · norm_num [F,beta]
  · norm_num
  · norm_num
end B2

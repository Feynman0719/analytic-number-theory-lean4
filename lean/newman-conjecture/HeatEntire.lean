import TimeZero
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Analytic.IsolatedZeros

noncomputable section
open MeasureTheory Complex Real Set Filter
open scoped Topology
namespace Newman

theorem phi_pos {u : ℝ} (hu : 0 ≤ u) : 0 < Phi u := by
  have hp (n : ℕ) (hn : n ≠ 0) : 0 < mode n u := by
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    have he : 1 ≤ Real.exp (4*u) := Real.one_le_exp (by positivity)
    have hc : 0 < 2*π*(n:ℝ)^2*Real.exp (4*u)-3 := by
      nlinarith [mul_le_mul_of_nonneg_right (show 1 ≤ (n:ℝ)^2 by nlinarith) (Real.exp_nonneg (4*u)),
        mul_le_mul_of_nonneg_left (show 1 ≤ (n:ℝ)^2*Real.exp (4*u) from one_le_mul_of_one_le_of_one_le (by nlinarith) he) Real.pi_pos.le,Real.pi_gt_three]
    unfold mode
    apply mul_pos _ (Real.exp_pos _)
    rw [show 9*u = 5*u+4*u by ring,Real.exp_add]
    have h := mul_pos (show 0 < π*(n:ℝ)^2*Real.exp (5*u) by positivity) hc
    linarith only [h]
  apply (summable_mode u).tsum_pos _ 1 (hp 1 one_ne_zero)
  intro n
  by_cases hn : n=0
  · simp [hn,mode]
  · exact (hp n hn).le

private def heatWeight (t u : ℝ) := Real.exp (t*u^2)*Phi u

private theorem heat_bound {t : ℝ} (ht : t ≤ 0) (u : ℝ) : |heatWeight t u| ≤ |Phi u| := by
  unfold heatWeight
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg u)))

theorem heat_zero_pos {t : ℝ} (ht : t≤0) : 0 < (H t 0).re := by
  have hi : IntegrableOn (heatWeight t) (Ioi 0) := by
    apply (integrable_phi_exp 0).norm.mono' ?_ (ae_of_all _ (fun u => by simpa [Real.norm_eq_abs] using heat_bound ht u))
    have hm := measurable_phi
    unfold heatWeight
    fun_prop
  have hpos {u : ℝ} (hu : 0<u) : 0<heatWeight t u := mul_pos (Real.exp_pos _) (phi_pos hu.le)
  have ha : 0 ≤ᵐ[volume.restrict (Ioi 0)] heatWeight t := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact (hpos hu).le
  have hp := (setIntegral_pos_iff_support_of_nonneg_ae ha hi).mpr (by
    have h : Function.support (heatWeight t) ∩ Ioi 0 = Ioi 0 := inter_eq_right.mpr (fun u hu => (hpos hu).ne')
    rw [h]
    simp)
  unfold H
  simp only [zero_mul,Complex.cos_zero,mul_one,integral_complex_ofReal,Complex.ofReal_re]
  exact hp

private def expTerm (t : ℝ) (k : ℂ) (u : ℝ) := (heatWeight t u : ℂ)*Complex.exp (k*u)
private def expD (t : ℝ) (k : ℂ) (u : ℝ) := expTerm t k u*u

private theorem norm_term {t : ℝ} (ht : t≤0) (k : ℂ) (u : ℝ) :
    ‖expTerm t k u‖ ≤ |Phi u| * Real.exp (k.re*u) := by
  simpa [expTerm,Complex.norm_exp,Real.norm_eq_abs] using mul_le_mul_of_nonneg_right (heat_bound ht u) (Real.exp_nonneg (k.re*u))

private theorem exp_int {t : ℝ} (ht : t≤0) (k : ℂ) : IntegrableOn (expTerm t k) (Ioi 0) := by
  apply (integrable_phi_exp k.re).norm.mono' ?_
  · filter_upwards with u
    simpa [Real.norm_eq_abs] using norm_term ht k u
  · have hm := measurable_phi
    unfold expTerm heatWeight
    fun_prop

private theorem transform_diff {t : ℝ} (ht : t≤0) :
    Differentiable ℂ (fun k => ∫ u in Ioi 0, expTerm t k u) := by
  intro z
  have hm := measurable_phi
  let a := ‖z‖+2
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z zero_lt_one)
      (F' := expD t) (bound := fun u => ‖Phi u*Real.exp (a*u)‖) _ (exp_int ht z) _ _ (integrable_phi_exp a).norm _).2.differentiableAt
  · exact .of_forall (fun k => (exp_int ht k).1)
  · unfold expD expTerm heatWeight
    fun_prop
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    intro k hk
    have hu' : 0 ≤ u := le_of_lt hu
    have hk' : ‖k-z‖ < 1 := by simpa [dist_eq_norm] using hk
    have hkr : k.re+1 ≤ a := by
      dsimp [a]
      linarith [norm_add_le (k-z) z, sub_add_cancel k z ▸ (norm_add_le (k-z) z),Complex.re_le_norm k]
    simp only [expD,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu',abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (|Phi u| * Real.exp (k.re*u))*Real.exp u :=
        mul_le_mul (norm_term ht k u) (by linarith [Real.add_one_le_exp u]) hu' (by positivity)
      _ ≤ _ := by
        rw [mul_assoc,← Real.exp_add]
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
        nlinarith [mul_le_mul_of_nonneg_right hkr hu']
  · filter_upwards with u
    intro k _
    have h := (((hasDerivAt_id' k).mul_const (u:ℂ)).cexp).const_mul (heatWeight t u : ℂ)
    unfold expD expTerm
    convert h using 1
    ring

theorem heat_entire {t : ℝ} (ht : t≤0) : Differentiable ℂ (H t) := by
  let F (k : ℂ) := ∫ u in Ioi 0, expTerm t k u
  have eq : H t = fun z => (F (z*I)+F (-z*I))/2 := by
    ext1 z
    unfold H F
    rw [← integral_add (exp_int ht _) (exp_int ht _),← integral_div]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    simp only [expTerm,heatWeight,Complex.cos]
    rw [show z*(u:ℂ)*I = z*I*u by ring, show -(z*(u:ℂ))*I = -z*I*u by ring]
    ring
  have hf : Differentiable ℂ F := transform_diff ht
  rw [eq]
  fun_prop

theorem heat_zeros_finite {t : ℝ} (ht : t≤0) (R : ℝ) :
    {z : ℂ | ‖z‖ ≤ R ∧ H t z = 0}.Finite := by
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr (heat_entire ht)
  rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hall | hn
  · have e := hall (mem_univ (0:ℂ))
    have hp := heat_zero_pos ht
    simp at e
    rw [e] at hp
    simp at hp
  · have hk := (isCompact_closedBall (0:ℂ) R).finite_sdiff_of_mem_codiscreteWithin
      ((codiscreteWithin_mono (subset_univ (Metric.closedBall (0:ℂ) R))) hn)
    apply hk.subset
    intro z hz
    exact ⟨by simpa [Metric.mem_closedBall] using hz.1, by simpa using hz.2⟩

end Newman

import PrefactorDerivative
import Mathlib.Analysis.Complex.LocallyUniformLimit

noncomputable section
open Complex MeasureTheory Set Real Filter
open scoped Topology
namespace Newman

private def cutoff (n : ℕ) (x : ℝ) := (Ioc 0 (n:ℝ)).indicator (fun y => (1-y/n)^n) x

private theorem cut_le (n : ℕ) (x : ℝ) : cutoff n x ≤ Real.exp (-x) := by
  unfold cutoff Set.indicator
  split_ifs with hx
  · exact one_sub_div_pow_le_exp_neg hx.2
  · exact Real.exp_nonneg _

private theorem cut_formula {n : ℕ} (hn : n≠0) {z : ℂ} (hz : 0<z.re) :
    (∫ x in Ioi (0:ℝ), (cutoff n x:ℂ)*(x:ℂ)^(z-1)) = Complex.GammaSeq z n := by
  rw [Complex.GammaSeq_eq_approx_Gamma_integral hz hn,intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
  have eq (x : ℝ) : (cutoff n x:ℂ)*(x:ℂ)^(z-1) =
      (Ioc 0 (n:ℝ)).indicator (fun y => (((1-y/n)^n:ℝ):ℂ)*(y:ℂ)^(z-1)) x := by
    by_cases h : x ∈ Ioc 0 (n:ℝ) <;> simp [cutoff,h]
  simp_rw [eq]
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict_of_subset Ioc_subset_Ioi_self]

private theorem cut_int (n : ℕ) {z : ℂ} (hz : 0<z.re) :
    IntegrableOn (fun x : ℝ => (cutoff n x:ℂ)*(x:ℂ)^(z-1)) (Ioi 0) := by
  apply (Complex.GammaIntegral_convergent hz).norm.mono' ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x _
    have hnon : 0≤cutoff n x := by
      unfold cutoff Set.indicator
      split_ifs with h
      · exact pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ h.2 (Nat.cast_nonneg _))) _
      · exact le_rfl
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnon,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (cut_le n x) (norm_nonneg _)
  · have hm (m : ℕ) : Measurable (cutoff m) := by unfold cutoff; exact Measurable.indicator (by fun_prop) measurableSet_Ioc
    fun_prop

private def remainder (n : ℕ) (z : ℂ) (x : ℝ) := ((Real.exp (-x)-cutoff n x : ℝ):ℂ)*(x:ℂ)^(z-1)

private theorem rem_int (n : ℕ) {z : ℂ} (hz : 0<z.re) : IntegrableOn (remainder n z) (Ioi 0) := by
  convert (Complex.GammaIntegral_convergent hz).sub (cut_int n hz) using 1
  ext x
  simp [remainder,sub_mul]

private theorem rem_integral {n : ℕ} (hn : n≠0) {z : ℂ} (hz : 0<z.re) :
    (∫ x in Ioi 0, remainder n z x) = Complex.Gamma z-Complex.GammaSeq z n := by
  rw [← cut_formula hn hz,Complex.Gamma_eq_integral hz,Complex.GammaIntegral,← integral_sub (Complex.GammaIntegral_convergent hz) (cut_int n hz)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  simp [remainder,sub_mul]

private theorem rem_norm {x : ℝ} (hx : 0<x) (n : ℕ) (z : ℂ) : ‖remainder n z x‖ =
    (Real.exp (-x)-cutoff n x)*x^(z.re-1) := by
  rw [remainder,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr (cut_le n x)),
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

private theorem endpoint {a : ℝ} (ha : 0<a) {n : ℕ} (hn : n≠0) :
    (∫ x in Ioi 0, ‖remainder n a x‖) = (Complex.Gamma a-Complex.GammaSeq a n).re := by
  rw [← rem_integral hn (by simpa : 0 < (a:ℂ).re)]
  change _ = RCLike.re (∫ x in Ioi 0, remainder n (a:ℂ) x)
  rw [← integral_re (rem_int n (z := a) ha)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  change ‖remainder n (a:ℂ) x‖ = (remainder n (a:ℂ) x).re
  rw [rem_norm hx]
  unfold remainder
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub,← Complex.ofReal_cpow (le_of_lt hx)]
  norm_cast

private theorem uniform_bound {a b : ℝ} (ha : 0<a) {z : ℂ} (haz : a≤z.re) (hzb : z.re≤b)
    {n : ℕ} (hn : n≠0) : ‖Complex.Gamma z-Complex.GammaSeq z n‖ ≤
    (Complex.Gamma a-Complex.GammaSeq a n).re+(Complex.Gamma b-Complex.GammaSeq b n).re := by
  have hb := (ha.trans_le haz).trans_le hzb
  rw [← rem_integral hn (ha.trans_le haz),← endpoint ha hn,← endpoint hb hn,
    ← integral_add (rem_int n (z := a) ha).norm (rem_int n (z := b) hb).norm]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae (rem_int n (ha.trans_le haz)).norm ((rem_int n (z := a) ha).norm.add (rem_int n (z := b) hb).norm)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  simp only [Pi.add_apply,rem_norm (show 0<x from hx),Complex.ofReal_re]
  have hx' : 0≤x := le_of_lt hx
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr (cut_le n x))
  rcases le_total x 1 with h|h
  · exact (Real.rpow_le_rpow_of_exponent_ge (show 0<x from hx) h (by linarith : a-1≤z.re-1)).trans (le_add_of_nonneg_right (Real.rpow_nonneg hx' _))
  · exact (Real.rpow_le_rpow_of_exponent_le h (by linarith : z.re-1≤b-1)).trans (le_add_of_nonneg_left (Real.rpow_nonneg hx' _))

theorem gammaSeq_locally_uniform :
    TendstoLocallyUniformlyOn (fun n z => Complex.GammaSeq z n) Complex.Gamma atTop {z | 0<z.re} := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro δ hδ z hz
  change 0 < z.re at hz
  let a := z.re/2
  let b := 2*z.re
  have ha : 0<a := half_pos hz
  have hz' : z ∈ {w : ℂ | a<w.re ∧ w.re<b} := by change a<z.re ∧ z.re<b; dsimp [a,b]; constructor <;> linarith
  have hnb := ((Complex.isOpen_re_gt a).inter (Complex.isOpen_re_lt b)).mem_nhds hz'
  refine ⟨{w : ℂ | a<w.re ∧ w.re<b}, mem_nhdsWithin_of_mem_nhds hnb,?_⟩
  have tend (y : ℝ) : Tendsto (fun n => (Complex.Gamma y-Complex.GammaSeq y n).re) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (continuous_re.tendsto _).comp ((tendsto_const_nhds (x := Complex.Gamma (y:ℂ))).sub (Complex.GammaSeq_tendsto_Gamma (y:ℂ)))
  have lim := (tend a).add (tend b)
  filter_upwards [lim.eventually_lt_const (by simpa using hδ : 0+0<δ),eventually_ne_atTop (0:ℕ)] with n h hn
  intro w hw
  rw [dist_eq_norm]
  exact (uniform_bound ha hw.1.le hw.2.le hn).trans_lt h

private theorem gammaSeq_diff {z : ℂ} (hz : 0<z.re) {n : ℕ} (hn : n≠0) :
    DifferentiableAt ℂ (fun s => Complex.GammaSeq s n) z := by
  have hn' : (n:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hw (k : ℕ) : z+(k:ℂ) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith [Nat.cast_nonneg (α := ℝ) k]
  unfold Complex.GammaSeq
  apply DifferentiableAt.div
  · exact (differentiableAt_id.const_cpow (Or.inl hn')).mul_const _
  · fun_prop
  · exact Finset.prod_ne_zero_iff.mpr (fun i _ => hw i)

theorem digamma_euler_limit {z : ℂ} (hz : 0<z.re) :
    Tendsto (fun n : ℕ => Complex.log (n:ℂ) - ∑ j ∈ Finset.range (n+1), (z+j)⁻¹)
      atTop (𝓝 (Complex.digamma z)) := by
  have hw (k : ℕ) : z+(k:ℂ) ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnz : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero (fun n h => hw n (by rw [h]; simp))
  have hlim := logDeriv_tendsto (Complex.isOpen_re_gt 0) hz gammaSeq_locally_uniform
    ((eventually_ne_atTop (0:ℕ)).mono (fun n hn x hx => (gammaSeq_diff hx hn).differentiableWithinAt)) hnz
  apply hlim.congr'
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  have hnat : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn
  have hpow : (n:ℂ)^z ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnat)
  have hdf : DifferentiableAt ℂ (fun x : ℂ => (n:ℂ)^x) z := differentiableAt_id.const_cpow (Or.inl hnat)
  unfold Complex.GammaSeq
  have hnfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp0 : (∏ i ∈ Finset.range (n+1), (z+i)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hw i)
  rw [logDeriv_fun_div (f := fun x : ℂ => (n:ℂ)^x*(n.factorial:ℂ))
    (g := fun x : ℂ => ∏ i ∈ Finset.range (n+1), (x+i)) z (mul_ne_zero hpow hnfac)
    hp0 (hdf.mul_const _) (by fun_prop)]
  rw [logDeriv_mul_const (f := fun x : ℂ => (n:ℂ)^x) z _ hnfac,
    logDeriv_fun_prod (f := fun (i:ℕ) (x:ℂ) => x+i) (fun i _ => hw i) (fun i _ => by fun_prop)]
  have hder := ((hasDerivAt_id' z).const_cpow (Or.inl hnat)).deriv
  have da (i : ℕ) : deriv (fun w : ℂ => w+(i:ℂ)) z = 1 := ((hasDerivAt_id' z).add_const (i:ℂ)).deriv
  simp only [logDeriv_apply,hder,da]
  field_simp [hpow]

end Newman

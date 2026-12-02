import Transfer

noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory Filter
open scoped Topology
namespace MR2016

def cutoff (b : ℝ) : ℕ := ⌊Real.exp b⌋₊ + 1
def fullSharp (u a b : ℝ) := sharp (cutoff b) u a b
lemma sharp_stable {N : ℕ} {a b : ℝ} (hab : a≤b) (hN : cutoff b≤N) (u : ℝ) :
    sharp N u a b = fullSharp u a b := by
  have e (t : ℝ) (ht : t≤b) : prefixSum (cutoff b) u t=prefixSum N u t := by
    apply Finset.sum_subset (Finset.range_mono hN)
    intro n _ hn
    have hn' : cutoff b ≤ n := by simpa using hn
    have hz : n≠0 := by dsimp [cutoff] at hn'; omega
    have h : ¬Real.log n ≤ t := by
      intro hj
      have x := Real.exp_le_exp.mpr (hj.trans ht)
      rw [Real.exp_log (by positivity : 0<(n:ℝ))] at x
      have := Nat.le_floor x
      dsimp [cutoff] at hn'; omega
    simp [h]
  simp only [fullSharp,sharp,e a hab,e b le_rfl]

def normalized (u s : ℝ) := (Real.exp (-s):ℂ)*smoothSum s u
private lemma coef_norm (b u : ℝ) (n : ℕ) : ‖coeff n*weight b u n‖=amp b n := by
  rw [←atom_eq,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (amp_nonneg _ _)]
private lemma domination {s b : ℝ} (hs : 0 ≤ s) (hb : s≤b) (u : ℝ) (n : ℕ) :
    ‖(Real.exp (-s):ℂ)*(coeff n*weight s u n)‖ ≤ Real.exp (b^2/4)*amp b n := by
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),coef_norm,amp,amp]
  rw [mul_left_comm _ (ArithmeticFunction.vonMangoldt n),mul_left_comm _ (ArithmeticFunction.vonMangoldt n),
    ←Real.exp_add,←Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ ArithmeticFunction.vonMangoldt_nonneg
  apply Real.exp_le_exp.mpr
  nlinarith [mul_nonneg (Real.log_natCast_nonneg n) (sub_nonneg.mpr hb),sq_nonneg s]

lemma normalized_cont {a b : ℝ} (ha : 0≤a) (u : ℝ) : ContinuousOn (normalized u) (Icc a b) := by
  have h : Summable (amp b) := by simpa only [coef_norm] using (smooth_summable b 0).norm
  change ContinuousOn (fun s => (Real.exp (-s):ℂ)*(∑' n, coeff n*weight s u n)) _
  simp_rw [←tsum_mul_left]
  exact continuousOn_tsum (fun n => (show Continuous (fun s : ℝ => (Real.exp (-s):ℂ)*(coeff n*weight s u n)) from by
    dsimp [weight]; fun_prop).continuousOn) (h.mul_left (Real.exp (b^2/4)))
    (fun n s hs => domination (ha.trans hs.1) hs.2 u n)

theorem unsmooth (u a b : ℝ) (ha : 0≤a) (hab : a≤b) :
    ‖(∫ s in a..b, normalized u s) - (mollMass:ℂ)*fullSharp u a b‖ ≤ endpointCost := by
  let F := fun (N : ℕ) (s : ℝ) => ∑ n ∈ Finset.range N, (Real.exp (-s):ℂ)*(coeff n*weight s u n)
  let M := Real.exp (b^2/4)*(∑' n, amp b n)
  have hsum : Summable (amp b) := by simpa only [coef_norm] using (smooth_summable b 0).norm
  have cont (N : ℕ) : Continuous (F N) := by dsimp [F,weight]; fun_prop
  have conv : Tendsto (fun N => ∫ s in a..b, F N s) atTop (𝓝 (∫ s in a..b, normalized u s)) := by
    simp only [intervalIntegral.integral_of_le hab]
    apply tendsto_integral_of_dominated_convergence (fun _ => M)
      (fun N => (cont N).aestronglyMeasurable) (by exact integrableOn_const (hs := measure_Ioc_lt_top.ne))
    · intro N
      exact (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs => by
        calc
          ‖F N s‖ ≤ _ := norm_sum_le _ _
          _ ≤ _ := Finset.sum_le_sum fun n (_ : n ∈ Finset.range N) => domination (ha.trans hs.1.le) hs.2 u n
          _ ≤ M := by rw [←Finset.mul_sum]; exact mul_le_mul_of_nonneg_left
                        (hsum.sum_le_tsum _ (fun i _ => amp_nonneg _ _)) (Real.exp_pos _).le)
    · exact ae_of_all _ fun s => ((smooth_summable s u).hasSum.mul_left (Real.exp (-s):ℂ)).tendsto_sum_nat
  apply le_of_tendsto (conv.sub_const ((mollMass:ℂ)*fullSharp u a b)).norm
  filter_upwards [eventually_ge_atTop (cutoff b)] with N hN
  simpa only [sharp_stable hab hN] using unsmooth_finite N u a b hab

end MR2016

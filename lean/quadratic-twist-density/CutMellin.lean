import ThetaEnvelope
import Mathlib.Analysis.MellinTransform

open Complex Real MeasureTheory Set Filter Asymptotics
open scoped Topology

namespace QuadTwistZeroDetect
noncomputable section

private theorem term_power (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (n : ℕ+) {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    ‖c n * (QuadTwist.gaussianMonomial j ((n:ℝ)*u) : ℝ)‖ ≤
      ((n:ℝ)^(-b)) * (Real.exp ((b+j.val)^2) * u^(-b)) := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  apply (mul_le_mul_of_nonneg_right (hc _) (abs_nonneg _)).trans
  rw [one_mul]
  apply (QuadTwist.gaussian_power_bound j hb (mul_pos hn hu)).trans_eq
  rw [Real.mul_rpow hn.le hu.le]; ring

theorem theta_power_envelope (j : Fin 2) {b : ℝ} (hb : 1 < b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (c : ℕ → ℂ), (∀ n, ‖c n‖ ≤ 1) → ∀ u : ℝ, 0 < u →
      ‖QuadTwist.thetaSeries j c u‖ ≤ K * u^(1/2-b) := by
  let w := fun n : ℕ+ ↦ (n:ℝ)^(-b)
  let A := Real.exp ((b+j.val)^2)
  have hw : Summable w := summable_pnat_iff_summable_nat.mpr
    (Real.summable_nat_rpow.mpr (by linarith))
  have hw₀ : 0 ≤ ∑' n, w n := tsum_nonneg fun n ↦ by dsimp [w]; positivity
  refine ⟨(∑' n, w n)*A, mul_nonneg hw₀ (Real.exp_pos _).le, ?_⟩
  intro c hc u hu
  have ht := hw.mul_right (A*u^(-b))
  have hn := ht.of_nonneg_of_le (fun n ↦ norm_nonneg _) (term_power j hc (b:=b) · (by linarith) hu)
  rw [QuadTwist.thetaSeries,norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left ((norm_tsum_le_tsum_norm hn).trans
    (hn.tsum_mono ht (term_power j hc (b:=b) · (by linarith) hu))) (sqrt_nonneg _)).trans_eq
  rw [tsum_mul_right,sub_eq_add_neg,Real.rpow_add hu,Real.sqrt_eq_rpow]; ring

theorem continuousOn_theta (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    {a : ℝ} (ha : 0 < a) : ContinuousOn (QuadTwist.thetaSeries j c) (Ioi a) := by
  apply ContinuousOn.mul (Complex.continuous_ofReal.comp Real.continuous_sqrt).continuousOn
  have hw : Summable (fun n : ℕ+ ↦ (n:ℝ)^(-(2:ℝ))) := summable_pnat_iff_summable_nat.mpr
    (Real.summable_nat_rpow.mpr (by norm_num))
  apply continuousOn_tsum _ (hw.mul_right (Real.exp ((2+(j.val:ℝ))^2)*a^(-(2:ℝ)))) _
  · intro n; unfold QuadTwist.gaussianMonomial; fun_prop
  · intro n u hu
    apply (term_power j hc n (b:=2) (by norm_num) (ha.trans hu)).trans
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by positivity) _)
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    exact Real.rpow_le_rpow_of_nonpos ha hu.le (by norm_num)

def cutTheta (j : Fin 2) (c : ℕ → ℂ) (a : ℝ) : ℝ → ℂ :=
  (Ioi a).indicator (QuadTwist.thetaSeries j c)

private theorem cut_estimates (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    {a : ℝ} (ha : 0 < a) : ∀ s : ℂ, DifferentiableAt ℂ (mellin (cutTheta j c a)) s ∧ MellinConvergent (cutTheta j c a) s := by
  have hmeas := (continuousOn_theta j hc ha).aestronglyMeasurable (μ := volume) measurableSet_Ioi
  obtain ⟨K,_,hK⟩ := theta_power_envelope j (b:=3) (by norm_num)
  have hi : Integrable (cutTheta j c a) := by
    apply (integrable_indicator_iff measurableSet_Ioi).2
    apply Integrable.mono' ((integrableOn_Ioi_rpow_of_lt (by norm_num : 1/2-(3:ℝ) < -1)
      ha).const_mul K) hmeas
    exact ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hK c hc u (ha.trans hu)
  intro s
  let b := max 2 (s.re+2)
  have hb : 1 < b := lt_of_lt_of_le (by norm_num) (le_max_left ..)
  obtain ⟨C,_,hC⟩ := theta_power_envelope j hb
  have ht : cutTheta j c a =O[atTop] (fun u : ℝ ↦ u^(-(b-1/2))) := by
    apply Asymptotics.IsBigO.of_bound C
    filter_upwards [eventually_gt_atTop a] with u hu
    rw [cutTheta,indicator_of_mem hu,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (ha.trans hu).le _),
      show -(b-1/2) = 1/2-b by ring]
    exact hC c hc u (ha.trans hu)
  have hst : s.re < b-1/2 := by have := le_max_right (2:ℝ) (s.re+2); dsimp [b]; linarith
  have hz : cutTheta j c a =O[𝓝[>] 0] (fun u : ℝ ↦ u^(-(s.re-1))) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ha)] with u hu
    simp [cutTheta,show u ∉ Ioi a from not_lt.mpr hu.le]
  exact ⟨mellin_differentiableAt_of_isBigO_rpow hi.integrableOn.locallyIntegrableOn ht hst hz (by linarith),
    mellinConvergent_of_isBigO_rpow hi.integrableOn.locallyIntegrableOn ht hst hz (by linarith)⟩

theorem differentiable_cutMellin (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    {a : ℝ} (ha : 0 < a) : Differentiable ℂ (mellin (cutTheta j c a)) :=
  fun s ↦ (cut_estimates j hc ha s).1

theorem convergent_cutMellin (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    {a : ℝ} (ha : 0 < a) (s : ℂ) : MellinConvergent (cutTheta j c a) s :=
  (cut_estimates j hc ha s).2

theorem cutMellin_eq (j : Fin 2) (c : ℕ → ℂ) {a : ℝ} (ha : 0 < a) (s : ℂ) :
    mellin (cutTheta j c a) s =
      ∫ u in Ioi a, (u:ℂ)^(s-1)*QuadTwist.thetaSeries j c u := by
  unfold mellin cutTheta
  rw [show (fun t : ℝ ↦ (t:ℂ)^(s-1) • (Ioi a).indicator (QuadTwist.thetaSeries j c) t) =
    (Ioi a).indicator (fun t : ℝ ↦ (t:ℂ)^(s-1)*QuadTwist.thetaSeries j c t) by
      ext t; by_cases ht : t ∈ Ioi a <;> simp [ht, smul_eq_mul]]
  rw [setIntegral_indicator measurableSet_Ioi, inter_eq_right.mpr (Ioi_subset_Ioi ha.le)]

end
end QuadTwistZeroDetect

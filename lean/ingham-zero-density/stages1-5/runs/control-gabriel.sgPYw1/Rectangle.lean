import Interpolation
import LogWindow
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Set MeasureTheory Ingham Fourth Filter
open scoped Topology
namespace Gabriel
theorem log_integrable (X : ℕ) {x e T : ℝ} (he : 0<e) (hT : 0≤T) :
    IntervalIntegrable (fun t => Real.log ‖detector (mollifier X) (line x t)‖) volume e (T+e) := by
  apply MeromorphicOn.intervalIntegrable_log_norm
  intro t ht
  rw [uIcc_of_le (show e≤T+e by linarith)] at ht
  have nz : line x t≠1 := by intro eq;have := congrArg im eq; simp [line] at this;linarith [ht.1]
  have m := mollifier_analytic X (line x t)
  have z := analyticOn_riemannZeta (line x t) nz
  have det : AnalyticAt ℂ (detector (mollifier X)) (line x t) :=
    z.mul (m.mul (analyticAt_const.sub (z.mul m)))
  have curve : AnalyticAt ℝ (line x) t := by
    simp only [funext (line_eq x)];exact analyticAt_const.add ((ofRealCLM.analyticAt t).mul analyticAt_const)
  exact (det.restrictScalars.comp curve).meromorphicAt
theorem log_to_moment (X : ℕ) {x e T p : ℝ} (hx : 1/2≤x) (hx' : x≤3/2) (he : 0<e)
    (he' : e≤1) (hT : 2≤T) (hp : 1≤p) (hp' : p≤2) :
    (∫ t in e..T+e, Real.log ‖detector (mollifier X) (line x t)‖) ≤
      2+3*(2*3^6:ℝ)^p*moment (localized X (T+2)) (x:ℂ) e (T+e) p := by
  let g (t : ℝ) := ‖localized X (T+2) (shift (x:ℂ) t)‖^p
  have c : Continuous g := (slice_cont (localized_diff X (by linarith)) (z:=(x:ℂ)) (show 0<x by linarith)).norm.rpow_const fun _ => Or.inr (by linarith)
  have ci := (cost_cont he (show e≤T+e by linarith)).intervalIntegrable (μ:=volume)
  let k := 3*(2*3^6:ℝ)^p
  have ci' := ci.const_mul 2
  have gi := (c.intervalIntegrable (μ:=volume) e (T+e)).const_mul k
  have m := intervalIntegral.integral_mono_on (by linarith : e≤T+e)
    (log_integrable (x:=x) X he (by linarith : 0≤T)) (ci'.add gi)
    (fun t ht => by simpa only [g,k,shift_line,ofReal_re,ofReal_im,add_zero] using pointwise_cost X hx hx' he he' hT ht hp hp')
  rw [intervalIntegral.integral_add ci' gi,intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at m
  have cost := logCost_integral he he' (show 1≤T+e by linarith)
  change _ ≤ 2+k*(∫ t in e..T+e,g t)
  linarith
/-- The logarithm on the left side of the Littlewood rectangle has an estimate
uniform as the lower height decreases to zero, including at real part one. -/
theorem rectangle_log (δ : ℝ) (hδ : 0<δ) :
    ∃ A B C : ℝ, 0<A ∧ 0<B ∧ 0<C ∧ ∀ (X : ℕ), 2≤X+1 →
    ∀ T e x : ℝ, 2≤T → 0<e → e≤1 →
    let K := (X:ℝ)+1
    let β := 1+δ/Real.log K
    let w := weight β x
    β≤3/2 → x∈Icc (1/2) β →
    (∫ t in e..T+e, Real.log ‖detector (mollifier X) (line x t)‖) ≤
      2+3*(2*3^6:ℝ)^(order w)*
        ((leftMass A B K T)^(leftPower w)*(rightMass C K T)^(rightPower w)) := by
  obtain ⟨A,B,C,hA,hB,hC,m⟩ := localized_rectangle δ hδ
  refine ⟨A,B,C,hA,hB,hC,?_⟩
  intro X hX T e x hT he he'
  dsimp only
  intro hb hx
  have hK : (2:ℝ)≤X+1 := by exact_mod_cast hX
  have β := lt_add_of_pos_right 1 (div_pos hδ (Real.log_pos (by linarith : (1:ℝ)<X+1)))
  have i := indices (strip_weight β hx)
  exact (log_to_moment X hx.1 (hx.2.trans hb) he he' hT i.2.1 i.2.2.1).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (m X hX T e x hT he.le he' hx) (by positivity)) _)
theorem eventually_left_edge {a : ℝ} (ha : 1/2<a) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 0<e ∧ e≤1 ∧ 1/2≤a-e := by
  filter_upwards [self_mem_nhdsWithin, (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show 0<a-1/2 by linarith)).filter_mono nhdsWithin_le_nhds] with e he h₁ h₂
  exact ⟨he,h₁.le,by linarith⟩
end Gabriel

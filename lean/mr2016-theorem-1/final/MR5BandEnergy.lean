import MR5DyadicTail
import MR5Multiplier

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
namespace MR2016

lemma positive_band_energy {l U H A K : ℝ} (lp : 0≤l) (lu : l≤U) (up : 0<U)
    (hp : 0≤H) (kp : 0≤K) (g q : ℝ → ℝ) (gc : Continuous g) (qc : Continuous q)
    (gn : ∀ t,0≤g t) (lo : ∀ t ∈ Icc 0 l,q t≤A)
    (mid : ∀ t ∈ Icc l U,q t≤K*g t)
    (high : ∀ T, U≤T → ∀ t ∈ Icc T (2*T), q t≤(K*(U/T)^2)*g t)
    (budget : ∀ T,U≤T → (∫ t in l..U,g t)+U/T*(∫ t in T..2*T,g t)≤H)
    (qi : IntegrableOn q (Ioi 0)) : (∫ t in Ioi 0,q t) ≤ l*A+3*K*H := by
  have band (T : ℝ) (ut : U≤T) : 0≤∫ t in T..2*T,g t :=
    intervalIntegral.integral_nonneg (by linarith) (fun t _ => gn t)
  have first := intervalIntegral.integral_nonneg (μ := volume) lu (fun t _ => gn t)
  have m := budget U le_rfl
  rw [div_self up.ne',one_mul] at m
  have b1 := intervalIntegral.integral_mono_on (μ := volume) lp (qc.intervalIntegrable ..) (intervalIntegrable_const) lo
  rw [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at b1
  have b2 := intervalIntegral.integral_mono_on (μ := volume) lu (qc.intervalIntegrable ..) ((gc.const_mul K).intervalIntegrable ..) mid
  rw [intervalIntegral.integral_const_mul] at b2
  have tail := dyadic_tail_integral up (mul_nonneg kp hp) q qc (fun T ut => by
    have tp := up.trans_le ut
    have b := intervalIntegral.integral_mono_on (μ := volume) (show T≤2*T by linarith) (qc.intervalIntegrable ..)
      ((gc.const_mul (K*(U/T)^2)).intervalIntegrable ..) (high T ut)
    rw [intervalIntegral.integral_const_mul] at b
    have d := budget T ut
    have part : U/T*(∫ t in T..2*T,g t)≤H := by linarith
    have k := mul_le_mul_of_nonneg_left part (mul_nonneg kp (div_nonneg up.le tp.le))
    exact b.trans (by linear_combination k))
  have join := intervalIntegral.integral_add_adjacent_intervals (qc.intervalIntegrable 0 l) (qc.intervalIntegrable l U) (μ := volume)
  have all := intervalIntegral.integral_interval_add_Ioi qi (qi.mono_set (Set.Ioi_subset_Ioi up.le))
  linarith [mul_le_mul_of_nonneg_left (by linarith [band U le_rfl] : (∫ t in l..U,g t)≤H) kp]

lemma whole_even_energy (q : ℝ → ℝ) (qi : Integrable q) (sym : ∀ t,q (-t)=q t) :
    (∫ t : ℝ,q t)=2*∫ t in Ioi 0,q t := by
  rw [←integral_add_compl measurableSet_Iic qi,compl_Iic]
  have eq := integral_comp_neg_Ioi 0 q
  simp only [neg_zero,sym] at eq
  rw [←eq]; ring

end MR2016

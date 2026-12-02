import LineSlope

noncomputable section
open Set Complex Real Filter
open scoped Topology
namespace Newman

private theorem mode_deriv (T v : ℝ) : HasDerivAt (relativeMode T)
    (I*(logDeriv prefactor (linePoint (T+v))-modelSlope T)*relativeMode T v) v := by
  let s := linePoint (T+v)
  have hs : 1<s.re := by norm_num [s,linePoint]
  have hsne := prefactor_ne_zero hs
  have h0 : prefactor (linePoint T)≠0 := prefactor_ne_zero (by norm_num [linePoint])
  let w (x : ℂ) := 2+I*((T:ℂ)+x)
  have hw : w v=s := by simp [w,s,linePoint]
  have hd := ((((hasDerivAt_id' (v:ℂ)).const_add (T:ℂ)).const_mul I).const_add 2)
  have hp := (analytic_prefactor (zero_lt_one.trans hs)).hasDerivAt
  rw [← hw] at hp
  have hp' := ((hp.comp (v:ℂ) (show HasDerivAt w (I*1) (v:ℂ) from hd)).div_const (prefactor (linePoint T)))
  have he := ((((hasDerivAt_id' (v:ℂ)).const_mul (-I)).mul_const (modelSlope T)).cexp)
  convert (hp'.mul he).comp_ofReal using 1
  · ext x; simp [relativeMode,w,linePoint]
  · simp only [hw,relativeMode,← show s = linePoint (T+v) from rfl,logDeriv, Pi.div_apply,
      Function.comp_apply,mul_one]
    field_simp [hsne,h0]
    ring

theorem relativeMode_error {T r v : ℝ} (hr : 0≤r) (hT : r<T) (hv : |v|≤r) :
    ‖relativeMode T v - 1‖ ≤ (7+r)/(T-r)*Real.exp (8*r)*|v| := by
  have h := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (mode_deriv T x).hasDerivWithinAt) (C := (7+r)/(T-r)*Real.exp (8*r)) (fun x hx => by
      rw [norm_mul,norm_mul,norm_I,one_mul]
      apply mul_le_mul (slope_local_error hr hT (abs_le.mpr hx)) _ (norm_nonneg _) (by positivity)
      exact (relativeMode_bound T x).trans (Real.exp_le_exp.mpr (by linarith [abs_le.mpr hx])))
    (show (0:ℝ)∈Icc (-r) r from ⟨by linarith,hr⟩) (abs_le.mp hv)
  have hp : prefactor (linePoint T)≠0 := prefactor_ne_zero (by norm_num [linePoint])
  simpa [show relativeMode T 0 = 1 by simp [relativeMode,hp],Real.norm_eq_abs] using h

theorem relativeMode_limit (v : ℝ) :
    Tendsto (fun T => relativeMode T v) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  apply squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _))
  · filter_upwards [eventually_gt_atTop |v|] with T hT
    exact relativeMode_error (abs_nonneg _) hT le_rfl
  · have hden : Tendsto (fun T : ℝ => T-|v|) atTop atTop := by simpa only [id_eq,sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-|v|) tendsto_id
    simpa using (((tendsto_const_nhds (x := 7+|v|)).div_atTop hden).mul_const (Real.exp (8*|v|))).mul_const |v|

theorem relativeMode_cont (T : ℝ) : Continuous (relativeMode T) :=
  continuous_iff_continuousAt.mpr (fun x => (mode_deriv T x).continuousAt)

end Newman

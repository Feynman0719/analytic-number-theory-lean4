import LineRecurrence

noncomputable section
open Set Complex Real Filter
open scoped Topology
namespace Newman

def modelSlope (T : ℝ) : ℂ := Complex.log (linePoint T/(2*(π:ℂ)))/2

def relativeMode (T v : ℝ) : ℂ :=
  prefactor (linePoint (T+v)) / prefactor (linePoint T) * Complex.exp (-I*v*modelSlope T)

private theorem lp_re (t : ℝ) : (linePoint t).re = 2 := by simp [linePoint]
private theorem lp_im (t : ℝ) : (linePoint t).im = t := by simp [linePoint]
private theorem lp_ne (t : ℝ) : linePoint t ≠ 0 := by
  intro h
  have := lp_re t
  simp [h] at this

private theorem model_deriv (T v : ℝ) : HasDerivAt (fun x : ℝ => modelSlope (T+x))
    (I/linePoint (T+v)/2) v := by
  let c : ℂ := 2*(π:ℂ)
  have hc : c≠0 := by dsimp [c]; exact mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero)
  have hm : linePoint (T+v)/c ∈ slitPlane := by
    apply Complex.mem_slitPlane_iff.mpr
    left
    dsimp [linePoint,c]
    rw [show (2:ℂ)*(π:ℂ) = ((2*π : ℝ):ℂ) by push_cast; rfl,Complex.div_ofReal_re]
    simp
    positivity
  let g (w : ℂ) := (2+I*((T:ℂ)+w))/c
  have hg := ((((hasDerivAt_id' (v:ℂ)).const_add (T:ℂ)).const_mul I).const_add 2).div_const c
  have hgv : g v = linePoint (T+v)/c := by simp [g,linePoint]
  rw [← hgv] at hm
  have he := (((Complex.hasDerivAt_log hm).comp (v:ℂ) (show HasDerivAt g (I*1/c) (v:ℂ) from by
    simpa only [g,linePoint,Complex.ofReal_add] using hg)).div_const 2).comp_ofReal
  convert he using 1
  · ext x; simp [g,modelSlope,linePoint,c]
  · rw [hgv]
    field_simp [hc,lp_ne]

private theorem log_variation {T r v : ℝ} (hr : 0≤r) (hT : r<T) (hv : |v|≤r) :
    ‖modelSlope (T+v)-modelSlope T‖ ≤ r/(T-r) := by
  have hnorm (x : ℝ) (hx : x ∈ Icc (-r) r) : T-r ≤ ‖linePoint (T+x)‖ := by
    have h := Complex.im_le_norm (linePoint (T+x))
    rw [lp_im] at h
    linarith [hx.1]
  have h := (convex_Icc (-r) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (model_deriv T x).hasDerivWithinAt) (C := 1/(T-r)) (fun x hx => by
      simp only [norm_div,norm_I,Complex.norm_ofNat]
      have h1 : 1/‖linePoint (T+x)‖ ≤ 1/(T-r) := by gcongr; exact hnorm x hx
      linarith [one_div_nonneg.mpr (norm_nonneg (linePoint (T+x)))])
    (show (0:ℝ)∈Icc (-r) r from ⟨by linarith,hr⟩) (abs_le.mp hv)
  simp only [add_zero,sub_zero,Real.norm_eq_abs] at h
  calc
    _ ≤ 1/(T-r)*|v| := h
    _ ≤ 1/(T-r)*r := by gcongr
    _ = _ := by ring

theorem slope_local_error {T r v : ℝ} (hr : 0≤r) (hT : r<T) (hv : |v|≤r) :
    ‖logDeriv prefactor (linePoint (T+v)) - modelSlope T‖ ≤ (7+r)/(T-r) := by
  have hn := Complex.im_le_norm (linePoint (T+v))
  rw [lp_im] at hn
  have hlow : T-r ≤ ‖linePoint (T+v)‖ := by linarith [(abs_le.mp hv).1]
  have h := prefactor_slope_bound (s := linePoint (T+v)) (lp_re _).ge
  have h' := log_variation hr hT hv
  calc
    _ ≤ ‖logDeriv prefactor (linePoint (T+v))-modelSlope (T+v)‖ +
        ‖modelSlope (T+v)-modelSlope T‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 7/(T-r) + r/(T-r) := by
      apply add_le_add _ h'
      exact h.trans (by gcongr)
    _ = _ := by ring

theorem relativeMode_bound (T v : ℝ) : ‖relativeMode T v‖ ≤ Real.exp (8*|v|) := by
  have hp := prefactor_vertical_ratio (s := linePoint T) (lp_re _).ge v
  rw [show linePoint T+I*v = linePoint (T+v) by simp [linePoint]; ring] at hp
  have him : |(modelSlope T).im| ≤ 2 := by
    rw [modelSlope, Complex.div_ofNat_im,Complex.log_im,abs_div]
    norm_num
    linarith [Complex.abs_arg_le_pi (linePoint T/(2*(π:ℂ))),Real.pi_lt_four]
  have hre : (-I*v*modelSlope T).re ≤ 2*|v| := by
    simp only [Complex.mul_re,Complex.neg_re,Complex.I_re,Complex.ofReal_re,zero_mul,
      Complex.I_im,Complex.ofReal_im,mul_zero,sub_self,Complex.mul_im,
      zero_add,neg_mul]
    have h := (le_abs_self (v*(modelSlope T).im)).trans_eq (abs_mul _ _)
    nlinarith [mul_le_mul_of_nonneg_left him (abs_nonneg v)]
  rw [relativeMode,norm_mul, Complex.norm_exp,show 8*|v| = 6*|v|+2*|v| by ring,Real.exp_add]
  gcongr

end Newman

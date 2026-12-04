import Curvature
open Real Set MeasureTheory FourierTransform Complex
noncomputable section
namespace CMQR.Mesh
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000
def vel (x : ℝ) : ℂ := 4*I/(dir x)^2 + (2*(π:ℂ))*𝓕 (momentF 1) x
def acc (x : ℝ) : ℂ := -16/(dir x)^3 + (2*(π:ℂ))*𝓕 (momentF 2) x

private theorem dirD (x : ℝ) : HasDerivAt dir (-2*I) x := by
  have hi : HasDerivAt (fun t : ℝ => (t:ℂ)) 1 x := by simpa using! (Complex.ofRealCLM.hasDerivAt (x:=x))
  change HasDerivAt (fun t : ℝ => 1-2*(t:ℂ)*I) _ x
  convert (hasDerivAt_const x (1:ℂ)).sub ((hi.const_mul 2).mul_const I) using 1; simp

theorem waveSplit (x : ℝ) : wave x=2/(dir x)+(2*(π:ℂ))*𝓕 (momentF 0) x := by
  have hp : Integrable positivePart := by
    unfold positivePart
    exact qInt.integrableOn.integrable_indicator measurableSet_Ioc
  have h : 𝓕 Q x=𝓕 (cutC 0) x+𝓕 positivePart x := by
    rw [qSplit]
    exact congrFun (VectorFourier.fourierIntegral_add (L:=innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner (show Integrable (cutC 0) from (cutInt 0).ofReal)
      hp) x
  have m : momentF 0=positivePart := by funext t; simp [momentF]
  rw [wave,h,cutTransform,m]; simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,mul_add]
  congr 1; field_simp [dirNe x,show (π:ℂ)≠0 by exact_mod_cast pi_pos.ne']

theorem waveDeriv (x : ℝ) : HasDerivAt wave (vel x) x := by
  rw [show wave=fun t => 2/dir t+(2*(π:ℂ))*𝓕 (momentF 0) t from funext waveSplit]
  have h := ((hasDerivAt_const x (2:ℂ)).div (dirD x) (dirNe x)).add ((mDeriv 0 x).const_mul (2*(π:ℂ)))
  convert h using 1; simp [vel]; ring

theorem velDeriv (x : ℝ) : HasDerivAt vel (acc x) x := by
  unfold vel
  have h := ((hasDerivAt_const x (4*I)).div ((dirD x).pow 2) (pow_ne_zero 2 (dirNe x))).add
    ((mDeriv 1 x).const_mul (2*(π:ℂ)))
  convert h using 1; simp [acc]; field_simp [dirNe x]; ring_nf; simp [I_sq]

theorem curvature (x : ℝ) : ‖acc x‖ ≤ 90 := by
  have hd : 1≤‖dir x‖ := by
    have h := Complex.abs_re_le_norm (dir x)
    simpa [dir,Complex.mul_re] using h
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_pow,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pi_pos]
  norm_num
  have h := posAcc x
  have hp : 1≤‖dir x‖^3 := one_le_pow₀ hd
  have div : 16/‖dir x‖^3≤16 := (div_le_iff₀ (by positivity)).2 (by linarith)
  linarith

theorem cellBound (a b s U : ℝ) (hs : 0≤s) (ht : s≤1) (ha : ‖wave a‖≤U)
    (hb : ‖wave b‖≤U) : ‖wave ((1-s)*a+s*b)‖≤U+90*(b-a)^2/8 := by
  let x := (1-s)*a+s*b
  let z := wave x
  by_cases hz : z=0
  · change ‖z‖≤_; rw [hz,norm_zero]; nlinarith [norm_nonneg (wave a),sq_nonneg (b-a)]
  let e := (star z)/((‖z‖:ℝ):ℂ)
  have he : ‖e‖=1 := by simp [e,norm_ne_zero_iff.mpr hz]
  have ez : (e*z).re=‖z‖ := by
    have hn : (‖z‖:ℂ)≠0 := by exact_mod_cast norm_ne_zero_iff.mpr hz
    have h : e*z=(‖z‖:ℂ) := by
      dsimp [e]; rw [div_mul_eq_mul_div, mul_comm ((starRingEnd ℂ) z) z,Complex.mul_conj,←Complex.sq_norm]
      push_cast; field_simp
    rw [h,Complex.ofReal_re]
  have proj (w : ℂ) : |(e*w).re|≤‖w‖ := (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,he,one_mul])
  have d (x : ℝ) := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((waveDeriv x).const_mul e)
  have v (x : ℝ) := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x ((velDeriv x).const_mul e)
  have h := scalarInterpolation (f:=fun t => (e*wave t).re) (v:=fun t => (e*vel t).re)
    (acc:=fun t => (e*acc t).re) (M:=90) (a:=a) (b:=b) (fun t => by simpa using! d t)
    (fun t => by simpa using! v t) (fun t => (abs_le.mp ((proj _).trans (curvature t))).1)
    (by norm_num) hs ht
  change (e*z).re≤_ at h; rw [ez] at h
  have ea := (le_abs_self _).trans ((proj _).trans ha)
  have eb := (le_abs_self _).trans ((proj _).trans hb)
  change ‖z‖≤_
  linarith [mul_le_mul_of_nonneg_left ea (sub_nonneg.mpr ht),mul_le_mul_of_nonneg_left eb hs]
end CMQR.Mesh

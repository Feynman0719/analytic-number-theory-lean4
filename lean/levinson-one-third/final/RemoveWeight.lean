import DifferentiateMoment
import BlockSandwich

noncomputable section
open Complex Set Filter MeasureTheory
open scoped Topology
namespace Levinson.Young

/-- Height changes by a factor two, while the length and the left edge stay fixed. -/
def logStretch (X : ℝ) := Real.log (2*X)/Real.log X

private theorem stretch_limit : Tendsto logStretch atTop (𝓝 1) := by
  have zl : Tendsto (fun X : ℝ ↦ Real.log 2/Real.log X) atTop (𝓝 0) := tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have lim := zl.add_const 1
  simp only [zero_add] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (1:ℝ)] with X hx
  unfold logStretch; rw [Real.log_mul (by norm_num) (by linarith)]
  field_simp [(Real.log_pos hx).ne']

private theorem stretch_ge {X : ℝ} (xp : 1<X) : 1≤logStretch X := by
  unfold logStretch; apply (one_le_div (Real.log_pos xp)).mpr (Real.log_le_log (by linarith) (by linarith))

def blockDensity (X R θ q t : ℝ) :=
  ‖zetaJet (Real.log X) q (sigma X R+t*I)*mollifier X R θ Polynomial.X (sigma X R+t*I)‖^2

private theorem blockDensity_cont {X R : ℝ} (hs : sigma X R<1) (θ q : ℝ) :
    Continuous (blockDensity X R θ q) := by
  let path := fun t : ℝ ↦ (sigma X R:ℂ)+t*I
  have pathc : Continuous path := by unfold path; fun_prop
  have reg (t : ℝ) : path t≠1 := by intro e; have re := congrArg Complex.re e; simp [path] at re; linarith
  have z : Continuous (fun t ↦ riemannZeta (path t)) := continuous_iff_continuousAt.mpr
    fun t ↦ (differentiableAt_riemannZeta (reg t)).continuousAt.comp pathc.continuousAt
  have z' : Continuous (fun t ↦ deriv riemannZeta (path t)) := continuous_iff_continuousAt.mpr
    fun t ↦ (analyticOn_riemannZeta _ (reg t)).deriv.continuousAt.comp pathc.continuousAt
  have m : Continuous (fun t ↦ mollifier X R θ Polynomial.X (path t)) := continuous_iff_continuousAt.mpr
    fun t ↦ (mollifier_analytic X R θ Polynomial.X (path t)).continuousAt.comp pathc.continuousAt
  exact ((z.add ((z'.const_mul (q:ℂ)).div_const (Real.log X:ℂ))).mul m).norm.pow 2

private theorem anchor_eq {X : ℝ} (xp : 1<X) (R θ q t : ℝ) :
    ‖zetaJet (Real.log (2*X)) (q*logStretch X) (sigma (2*X) (R*logStretch X)+t*I)*
      mollifier (2*X) (R*logStretch X) (θ/logStretch X) Polynomial.X (sigma (2*X) (R*logStretch X)+t*I)‖^2
      = blockDensity X R θ q t := by
  have p : 0<X := by linarith
  have y : 0<2*X := by positivity
  have hl := Real.log_pos xp
  have hy := Real.log_pos (by linarith : 1<2*X)
  have length : (2*X)^(θ/logStretch X)=X^θ := by
    rw [Real.rpow_def_of_pos y,Real.rpow_def_of_pos p]
    congr 1; unfold logStretch; field_simp
  have height : sigma (2*X) (R*logStretch X)=sigma X R := by
    unfold sigma logStretch; field_simp
  have jet (s : ℂ) : zetaJet (Real.log (2*X)) (q*logStretch X) s=zetaJet (Real.log X) q s := by
    unfold zetaJet logStretch; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hl.ne',Complex.ofReal_ne_zero.mpr hy.ne']
  unfold blockDensity mollifier
  rw [height,length,jet]

private theorem anchored_integral {X : ℝ} (xp : 1<X) (R θ q : ℝ) {b : Bool} {W : ℝ} {J : ℕ}
    (win : Window (2*X) W J (fun t ↦ (dyadicCut b X t:ℂ))) :
    weightedMoment (2*X) (R*logStretch X) (θ/logStretch X) (q*logStretch X) (fun t ↦ (dyadicCut b X t:ℂ)) =
      ((∫ t,dyadicCut b X t*blockDensity X R θ q t:ℝ):ℂ) := by
  unfold weightedMoment
  simp_rw [anchor_eq xp,←Complex.ofReal_mul]
  rw [intervalIntegral.integral_ofReal]
  congr 1
  rw [intervalIntegral.integral_of_le (by linarith),←integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have z : dyadicCut b X t=0 := by
    by_contra nz
    exact ht (win.supported (Complex.ofReal_ne_zero.mpr nz))
  simp [z]

private theorem varying_constant (R q : ℝ) {θ : ℝ} (tp : 0<θ) :
    Tendsto (fun X ↦ parameterMain (R*logStretch X) (θ/logStretch X) (q*logStretch X)) atTop (𝓝 (parameterMain R θ q)) := by
  let f := fun (p : (ℝ×ℝ)×ℝ) ↦ ∫ v : ℝ in 0..1, ∫ u : ℝ in 0..1,
    Real.exp (2*p.1.1*v)*((1-p.2*v)*(1+p.1.2*p.1.1*u)-p.2*p.1.2*u)^2
  have cf : Continuous f := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    fun_prop
  have r : Tendsto (fun X ↦ R*logStretch X) atTop (𝓝 R) := by simpa using stretch_limit.const_mul R
  have t : Tendsto (fun X ↦ θ/logStretch X) atTop (𝓝 θ) := by
    have h := (tendsto_const_nhds (x:=θ) (f:=atTop (α:=ℝ))).div stretch_limit one_ne_zero
    convert h using 1
    rw [div_one]
  have d : Tendsto (fun X ↦ q*logStretch X) atTop (𝓝 q) := by simpa using stretch_limit.const_mul q
  have n := cf.continuousAt.tendsto.comp ((r.prodMk_nhds t).prodMk_nhds d)
  exact tendsto_const_nhds.add (n.div t tp.ne')

private theorem cut_average (b : Bool) {R θ : ℝ} (tp : 0<θ) (th : θ<1/2) (q : ℝ) :
    Tendsto (fun X : ℝ ↦ (∫ t,dyadicCut b X t*blockDensity X R θ q t)/X) atTop (𝓝 (parameterMain R θ q)) := by
  let B := 2*(|R|+|q|+1)
  have bp : 0≤B := by dsimp only [B]; positivity
  obtain ⟨J,est⟩ := smooth_length_moments tp th bp
  obtain ⟨W,wp,windows⟩ := dyadic_windows J
  obtain ⟨C,cp,ev⟩ := est W wp
  have twice : Tendsto (fun X : ℝ ↦ 2*X) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  let m := fun X ↦ parameterMain (R*logStretch X) (θ/logStretch X) (q*logStretch X)
  let a := fun X : ℝ ↦ (∫ t,dyadicCut b X t*blockDensity X R θ q t)/X
  let u := fun X : ℝ ↦ (∫ t,dyadicCut b X t)/X
  have err : ∀ᶠ X : ℝ in atTop, ‖a X-m X*u X‖ ≤ (2*C)/Real.log (2*X) := by
    filter_upwards [twice.eventually ev,eventually_gt_atTop (1:ℝ),
      Real.tendsto_log_atTop.eventually_ge_atTop 4,stretch_limit.eventually_lt_const (by norm_num : (1:ℝ)<2)]
      with X e xp lg s2
    have x0 : 0<X := by linarith
    have s1 := stretch_ge xp
    have sp : 0<logStretch X := by linarith
    obtain ⟨win,amp⟩ := windows x0 lg b
    have bound (z : ℝ) (hz : |z|≤|R|+|q|+1) : |z*logStretch X|≤B := by
      rw [abs_mul,abs_of_pos sp]; dsimp only [B]
      nlinarith only [mul_le_mul_of_nonneg_left s2.le (abs_nonneg z),hz]
    have h := e (κ:=θ/logStretch X) (R:=R*logStretch X) (d:=q*logStretch X)
      (div_le_div_of_nonneg_left tp.le sp s2.le) (div_le_self tp.le s1)
      (bound R (by linarith [abs_nonneg q])) (bound q (by linarith [abs_nonneg R])) win (fun t _ ↦ amp t)
    rw [anchored_integral xp R θ q win,integral_complex_ofReal,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real] at h
    dsimp only [a,m,u]
    rw [←mul_div_assoc,←sub_div,norm_div,Real.norm_of_nonneg x0.le,div_le_iff₀ x0]
    apply h.trans_eq; ring
  have errlim : Tendsto (fun X ↦ a X-m X*u X) atTop (𝓝 0) := squeeze_zero_norm' err
    (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp twice))
  have main : Tendsto (fun X ↦ m X*u X) atTop (𝓝 (parameterMain R θ q)) := by
    simpa using (varying_constant R q tp).mul (cut_mass_tendsto b)
  simpa only [sub_add_cancel,zero_add] using errlim.add main

theorem sharp_moment_limit {R θ : ℝ} (rp : 0<R) (tp : 0<θ) (th : θ<1/2) (q : ℝ) :
    Tendsto (fun X : ℝ ↦ (∫ t : ℝ in X..2*X,blockDensity X R θ q t)/X) atTop (𝓝 (parameterMain R θ q)) := by
  have sandwich : ∀ᶠ X : ℝ in atTop, (∫ t,dyadicCut false X t*blockDensity X R θ q t)/X ≤
      (∫ t : ℝ in X..2*X,blockDensity X R θ q t)/X ∧
      (∫ t : ℝ in X..2*X,blockDensity X R θ q t)/X ≤ (∫ t,dyadicCut true X t*blockDensity X R θ q t)/X := by
    filter_upwards [eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop 4] with X xp lg
    have p : 0<X := by linarith
    have s : sigma X R<1 := by unfold sigma; have := div_pos rp (Real.log_pos xp); linarith
    have h := sharp_sandwich p lg (blockDensity_cont s θ q) (fun t ↦ sq_nonneg _)
    exact ⟨div_le_div_of_nonneg_right h.1 p.le,div_le_div_of_nonneg_right h.2 p.le⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (cut_average (R:=R) false tp th q)
    (cut_average (R:=R) true tp th q) (sandwich.mono fun _ h ↦ h.1) (sandwich.mono fun _ h ↦ h.2)

theorem block_moments {R θ : ℝ} (rp : 0<R) (tp : 0<θ) (th : θ<1/2) :
    BlockMoments R θ Polynomial.X (linearMomentConstant R θ) := by
  constructor
  · simpa only [parameterMain_one,blockDensity,zetaJet,Complex.ofReal_one,one_mul,blockMean,V]
      using sharp_moment_limit rp tp th 1
  · refine ⟨parameterMain R θ 0+1,?_⟩
    have e := (sharp_moment_limit rp tp th 0).eventually_lt_const (by linarith : parameterMain R θ 0<parameterMain R θ 0+1)
    filter_upwards [e] with X h
    simpa only [blockMean,blockDensity,zetaJet,Complex.ofReal_zero,zero_mul,zero_div,add_zero] using h.le

end Levinson.Young

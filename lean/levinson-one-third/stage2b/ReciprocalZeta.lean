import DiagonalShift
import ClassicalRegion
import VkGrowthPow

noncomputable section
open Complex Filter Set Asymptotics
open scoped Topology
namespace Levinson.Young

/-- Regularized inverse of ζ, including its simple zero at one. -/
def reciprocalZeta (s : ℂ) := (s-1) / riemannZeta₁ s

theorem reciprocal_agrees {s : ℂ} (hs : s≠1) : reciprocalZeta s=(riemannZeta s)⁻¹ := by
  rw [inv_riemannZeta_eq_sub_mul_of_ne_one hs, reciprocalZeta, div_eq_mul_inv]

theorem reciprocal_at_one : reciprocalZeta 1=0 := by simp [reciprocalZeta]

theorem reciprocal_analytic {s : ℂ} (h : riemannZeta₁ s≠0) : AnalyticAt ℂ reciprocalZeta s := by
  unfold reciprocalZeta
  exact ((analyticAt_id (𝕜:=ℂ) (z:=s)).sub (analyticAt_const (v:=(1:ℂ)))).div (differentiable_riemannZeta₁.analyticAt s) h

theorem reciprocal_deriv_one : HasDerivAt reciprocalZeta (1:ℂ) (1:ℂ) := by
  have e := ((hasDerivAt_id (1:ℂ)).sub_const 1).div
    (differentiable_riemannZeta₁.differentiableAt (x:=1)).hasDerivAt (by simp)
  change HasDerivAt ((fun x : ℂ ↦ x-1) / riemannZeta₁) (1:ℂ) (1:ℂ)
  simpa using e

theorem reciprocal_taylor : (fun s ↦ reciprocalZeta s-(s-1)) =O[𝓝 (1:ℂ)] (fun s ↦ (s-1)^2) := by
  have h : (fun s ↦ (riemannZeta₁ s)⁻¹-1) =O[𝓝 (1:ℂ)] (·-1) := by
    simpa using ((differentiable_riemannZeta₁.differentiableAt (x:=1)).inv (by simp)).isBigO_sub
  convert (isBigO_refl (fun s : ℂ ↦ s-1) (𝓝 1)).mul h using 1 <;> ext s <;> simp only [reciprocalZeta, div_eq_mul_inv, pow_two]; ring

theorem reciprocal_classical_region : ∃ c : ℝ, 0<c ∧ ∀ s : ℂ,
    1-c/Real.log (|s.im|+2) ≤ s.re → AnalyticAt ℂ reciprocalZeta s := by
  obtain ⟨c,cp,region⟩ := ShortPrimes.ClassicalRegion.classical_nonvanishing
  refine ⟨c,cp,fun s hs ↦ reciprocal_analytic ?_⟩
  rcases eq_or_ne s 1 with rfl|ne
  · simp
  · intro hz; apply region s hs
    rw [riemannZeta_eq_inv_sub_mul ne,hz,mul_zero]


/-- Borel–Carathéodory for the logarithm normalized at the centre.
Both the upper bound for g and the inverse bound at zero enter explicitly. -/
theorem inverse_on_half_disc {R B : ℝ} (rp : 0<R) (b1 : 1<B) {g : ℂ → ℂ}
    (ga : AnalyticOnNhd ℂ g (Metric.ball 0 R)) (nz : ∀ z ∈ Metric.ball 0 R, g z≠0)
    (up : ∀ z ∈ Metric.ball 0 R, ‖g z‖≤B) (low : ‖(g 0)⁻¹‖≤B) {z : ℂ} (hz : ‖z‖≤R/2) :
    ‖(g z)⁻¹‖≤B^5 := by
  have hlog : DifferentiableOn ℂ (logDeriv g) (Metric.ball 0 R) :=
    ga.deriv.differentiableOn.div ga.differentiableOn nz
  obtain ⟨G,g0,gd⟩ := hlog.isExactOn_ball.with_val_at 0 0
  have eqD : EqOn (logDeriv (fun x ↦ exp (G x))) (logDeriv g) (Metric.ball 0 R) := by
    intro x hx
    rw [logDeriv_apply,((gd x hx).cexp).deriv]; field_simp
  obtain ⟨u,_,eu⟩ := (logDeriv_eqOn_iff (fun x hx ↦ (gd x hx).cexp.differentiableAt.differentiableWithinAt)
    ga.differentiableOn Metric.isOpen_ball (convex_ball (0:ℂ) R).isPreconnected nz
    (fun x _ ↦ exp_ne_zero (G x))).mp eqD
  have e (x) (hx : x∈Metric.ball 0 R) : exp (G x)=u*g x := eu hx
  have u0 : u=(g 0)⁻¹ := by
    rw [← one_div,eq_div_iff (nz 0 (Metric.mem_ball_self rp))]
    simpa [g0] using (e 0 (Metric.mem_ball_self rp)).symm
  have normE (x) (hx : x∈Metric.ball 0 R) : Real.exp (G x).re=‖(g 0)⁻¹‖*‖g x‖ := by
    rw [← Complex.norm_exp,e x hx,u0,norm_mul]
  have bl := Real.log_pos b1
  have lg (x) (hx : x∈Metric.ball 0 R) : (G x).re≤2*Real.log B := by
    apply Real.exp_le_exp.mp
    rw [normE _ hx,two_mul,Real.exp_add,Real.exp_log (zero_lt_one.trans b1)]
    exact mul_le_mul low (up x hx) (norm_nonneg _) (by linarith)
  have inside : z∈Metric.ball 0 R := mem_ball_zero_iff.mpr (by linarith)
  have bc := Complex.borelCaratheodory_zero (by positivity : 0<2*Real.log B)
    (fun x hx ↦ (gd x hx).differentiableAt.differentiableWithinAt) lg rp inside g0
  have normG : ‖G z‖≤4*Real.log B := bc.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_nonneg bl.le (sub_nonneg.mpr hz)]))
  have re := (abs_le.mp ((abs_re_le_norm (G z)).trans normG)).1
  have step := Real.exp_le_exp.mpr (show -(G z).re≤4*Real.log B by linarith)
  rw [Real.exp_neg,normE z inside,show Real.exp (4*Real.log B)=(Real.exp (Real.log B))^4 by simpa using Real.exp_nat_mul (Real.log B) 4,Real.exp_log (by linarith)] at step
  have nz0 := nz 0 (Metric.mem_ball_self rp)
  rw [mul_inv,norm_inv,inv_inv] at step
  rw [norm_inv]
  calc
    _ = ‖(g 0)⁻¹‖*(‖g 0‖*‖g z‖⁻¹) := by rw [norm_inv,← mul_assoc,inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz0),one_mul]
    _ ≤ B*B^4 := mul_le_mul low step (by positivity) (by linarith)
    _ = _ := by ring


private theorem classical_strip_growth : ∃ K H : ℝ, 1≤K ∧ 3≤H ∧ ∀ z : ℂ, H≤z.im →
    1-1/Real.log z.im ≤ z.re → z.re≤3 → ‖riemannZeta z‖ ≤ K*Real.log z.im := by
  obtain ⟨K,t₀,k1,_,grow⟩ := Salt.Vk.zeta_growth_pow
  have small := (isLittleO_log_rpow_rpow_atTop (2:ℝ) (by norm_num : (0:ℝ)<1/4)).bound
    (show (0:ℝ)<1/1000 by norm_num)
  obtain ⟨H,hH⟩ := eventually_atTop.1 (Real.tendsto_log_atTop.eventually small)
  refine ⟨K,max (max H t₀) (Real.exp 3+3),k1,by have := Real.exp_pos 3; grind,?_⟩
  intro z hz lo hi
  have ll : 3<Real.log z.im := (Real.lt_log_iff_exp_lt (by have := Real.exp_pos 3; grind)).2 (by grind)
  have lp : 0<Real.log z.im := by linarith
  have s := hH z.im (by grind)
  simp only [Real.rpow_two, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (Real.log z.im))),
    abs_of_nonneg (Real.rpow_nonneg lp.le _)] at s
  have cmp : 1/Real.log z.im ≤ Salt.Vk.vkTheta z.im := by
    unfold Salt.Vk.vkTheta
    have a := Real.rpow_pos_of_pos lp (3/4:ℝ)
    have b := Real.log_pos (by linarith : 1<Real.log z.im)
    apply (div_le_div_iff₀ lp (mul_pos a (sq_pos_of_pos b))).2
    have h := mul_le_mul_of_nonneg_left s a.le
    rw [show (Real.log z.im)^(3/4:ℝ)*((1/1000)*(Real.log z.im)^(1/4:ℝ)) =
        (1/1000)*((Real.log z.im)^(3/4:ℝ)*(Real.log z.im)^(1/4:ℝ)) by ring,
      ← Real.rpow_add lp,show (3/4:ℝ)+1/4=1 by norm_num,Real.rpow_one] at h
    linarith
  simpa only [Complex.re_add_im] using grow z.re z.im (by grind) (by linarith) hi

/-- Uniform reciprocal bound on the narrowed classical strip at positive heights. -/
theorem reciprocal_polylog_positive : ∃ d C H : ℝ, 0<d ∧ 0<C ∧ 3≤H ∧
    ∀ σ t : ℝ, H≤t → 1-d/Real.log (3*t+2)≤σ →
    ‖reciprocalZeta ((σ:ℂ)+t*I)‖≤(C*Real.log (3*t+2))^5 := by
  obtain ⟨c,cp,region⟩ := ShortPrimes.ClassicalRegion.classical_nonvanishing
  obtain ⟨K,H,k1,H3,grow⟩ := classical_strip_growth
  let d := min c 1/16
  have dp : 0<d := by dsimp only [d]; positivity
  have dc : 16*d≤c := by dsimp only [d]; linarith [min_le_left c 1]
  have d1 : 16*d≤1 := by dsimp only [d]; linarith [min_le_right c 1]
  let C := K+2+1/d
  have cp' : 1<C := by dsimp only [C]; linarith [one_div_pos.mpr dp]
  refine ⟨d,C,H+Real.exp 2+4,dp,by linarith,by linarith [Real.exp_pos 2],?_⟩
  intro σ t ht hs
  let L := Real.log (3*t+2)
  have t3 : 3<t := by linarith [Real.exp_pos 2]
  have l2 : 2<L := (Real.lt_log_iff_exp_lt (by linarith)).2 (by linarith)
  let δ := d/L
  have δp : 0<δ := div_pos dp (by linarith)
  have δ1 : 4*δ<1 := by dsimp only [δ]; rw [mul_div_assoc',div_lt_iff₀ (by linarith)]; linarith
  let a : ℂ := ((1+δ:ℝ):ℂ)+t*I
  let z : ℂ := (σ:ℂ)+t*I
  have zi : z.im=t := by simp [z]
  have ne : z≠1 := by intro h; rw [h] at zi; simp at zi; linarith
  change ‖reciprocalZeta z‖≤(C*L)^5
  rw [reciprocal_agrees ne]
  have cb : 1<C*L := by nlinarith
  have anchor : 1+1/δ≤C*L := by
    dsimp only [δ,C]; rw [one_div_div]; field_simp; nlinarith [mul_le_mul_of_nonneg_right k1 (show 0≤L*d by positivity)]
  by_cases right : 1+δ≤σ
  · have h := Salt.SW.norm_zeta_inv_cline_le (by linarith : 1<σ) t
    exact (h.trans (by linarith [one_div_le_one_div_of_le δp (show δ≤σ-1 by linarith)])).trans
      (le_self_pow₀ cb.le (by decide : 5≠0))
  let g := fun w : ℂ ↦ riemannZeta (a+w)
  have data (w : ℂ) (hw : w∈Metric.ball 0 (4*δ)) :
      a+w≠1 ∧ g w≠0 ∧ ‖g w‖≤C*L := by
    let v := a+w
    have wn := mem_ball_zero_iff.mp hw
    have wi := abs_le.mp (abs_im_le_norm w)
    have wr := abs_le.mp (abs_re_le_norm w)
    have vi : v.im=t+w.im := by simp [v,a]
    have vr : v.re=1+δ+w.re := by simp [v,a]
    have vih : H≤v.im := by linarith [Real.exp_pos 2]
    have hip : 1<v.im := by linarith
    have lm : 0<Real.log v.im := Real.log_pos hip
    have lmp : 0<Real.log (|v.im|+2) := Real.log_pos (by rw [abs_of_pos (by linarith : 0<v.im)]; linarith)
    have lc : Real.log (|v.im|+2)≤L := by apply Real.log_le_log (by positivity); rw [abs_of_pos (by linarith : 0<v.im)]; linarith
    have lg : Real.log v.im≤L := Real.log_le_log (by linarith) (by linarith)
    have q : 3*δ ≤ c/Real.log (|v.im|+2) := by
      apply le_trans _ (div_le_div_of_nonneg_left cp.le lmp lc)
      dsimp only [δ]; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have q' : 3*δ ≤ 1/Real.log v.im := by
      apply le_trans _ (one_div_le_one_div_of_le lm lg)
      dsimp only [δ]; rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hi : v≠1 := by intro he; rw [he] at hip; norm_num at hip
    refine ⟨hi,region v (by linarith),(grow v vih (by linarith) (by linarith)).trans ?_⟩
    apply (mul_le_mul_of_nonneg_left lg (by linarith)).trans
    exact mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith [one_div_pos.mpr dp]) (by linarith)
  have ga : AnalyticOnNhd ℂ g (Metric.ball 0 (4*δ)) := by
    intro w hw
    exact (show AnalyticAt ℂ riemannZeta (a+w) from (show DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) from fun x hx ↦ (differentiableAt_riemannZeta hx).differentiableWithinAt).analyticAt (isOpen_compl_singleton.mem_nhds (data w hw).1)).comp (by fun_prop : AnalyticAt ℂ (fun u : ℂ ↦ a+u) w)
  have low : ‖(g 0)⁻¹‖≤C*L := by
    have h := Salt.SW.norm_zeta_inv_cline_le (by linarith : 1<1+δ) t
    simpa [g,a] using h.trans (by simpa using anchor : 1+1/(1+δ-1)≤C*L)
  have inside : ‖z-a‖≤4*δ/2 := by
    have h : z-a=((σ-(1+δ):ℝ):ℂ) := by push_cast; dsimp only [z,a]; push_cast; ring
    rw [h,Complex.norm_real,Real.norm_eq_abs,abs_le]; change 1-δ≤σ at hs; constructor <;> linarith
  have est := inverse_on_half_disc (by positivity) cb ga (fun w hw ↦ (data w hw).2.1)
    (fun w hw ↦ (data w hw).2.2) low inside
  simpa [g] using est


open scoped ComplexConjugate in
theorem reciprocal_polylog : ∃ d C : ℝ, 0<d ∧ 0<C ∧ ∀ z : ℂ,
    1-d/Real.log (3*|z.im|+2)≤z.re →
    AnalyticAt ℂ reciprocalZeta z ∧ ‖reciprocalZeta z‖≤C*(1+Real.log (3*|z.im|+2))^5 := by
  obtain ⟨b,B,H,bp,Bp,H3,bound⟩ := reciprocal_polylog_positive
  obtain ⟨c,cp,reg⟩ := reciprocal_classical_region
  let d := min (min b c) (Real.log 2)
  have dp : 0<d := lt_min (lt_min bp cp) (Real.log_pos (by norm_num))
  have db : d≤b := (min_le_left ..).trans (min_le_left ..)
  have dc : d≤c := (min_le_left ..).trans (min_le_right ..)
  let L := fun z : ℂ ↦ Real.log (3*|z.im|+2)
  have ll (z : ℂ) : Real.log 2≤L z := Real.log_le_log (by norm_num) (by linarith [abs_nonneg z.im])
  have lp (z : ℂ) : 0<L z := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le (ll z)
  let D := {z : ℂ | 1-d/L z ≤ z.re}
  have ac (z : ℂ) (hz : z∈D) : AnalyticAt ℂ reciprocalZeta z := by
    apply reg
    have lg : 0<Real.log (|z.im|+2) := Real.log_pos (by linarith [abs_nonneg z.im])
    have lc : Real.log (|z.im|+2) ≤ L z := Real.log_le_log (by positivity) (by linarith [abs_nonneg z.im])
    exact (sub_le_sub_left ((div_le_div_of_nonneg_right dc (lp z).le).trans (div_le_div_of_nonneg_left cp.le lg lc)) _).trans hz
  have cl : IsClosed D := by
    apply isClosed_le _ Complex.continuous_re
    have clg : Continuous L := (by fun_prop (disch := intros; positivity) : Continuous (fun z : ℂ ↦ Real.log (3*|z.im|+2)))
    exact continuous_const.sub (continuous_const.div clg fun z ↦ (lp z).ne')
  obtain ⟨U,hU⟩ := ((ProperSpace.isCompact_closedBall (0:ℂ) (H+4)).inter_right cl).exists_bound_of_continuousOn
    (fun z hz ↦ (ac z hz.2).continuousAt.continuousWithinAt)
  let C := max (max 2 U) (B^5)
  have two : 2≤C := (le_max_left ..).trans (le_max_left ..)
  refine ⟨d,C,dp,by linarith,fun z hz ↦ ⟨ac z hz,?_⟩⟩
  have one := one_le_pow₀ (by linarith [lp z] : 1≤1+L z) (n:=5)
  have lower : C≤C*(1+L z)^5 := le_mul_of_one_le_right (by linarith) one
  by_cases hh : H≤|z.im|
  · have h := bound z.re |z.im| hh (show 1-b/L z≤z.re from
      (sub_le_sub_left (div_le_div_of_nonneg_right db (lp z).le) _).trans hz)
    have eq : ‖reciprocalZeta z‖=‖reciprocalZeta ((z.re:ℂ)+(|z.im|:ℝ)*I)‖ := by
      rcases le_or_gt 0 z.im with hi|hi
      · rw [abs_of_nonneg hi,Complex.re_add_im]
      · rw [abs_of_neg hi]
        have e : ((z.re:ℂ)+((-z.im:ℝ):ℂ)*I)=conj z := by apply Complex.ext <;> simp
        have ne : z≠1 := by intro eq; simp [eq] at hi
        have nc : conj z ≠1 := by intro e; apply ne; simpa using congrArg (starRingEnd ℂ) e
        rw [e,reciprocal_agrees ne,reciprocal_agrees nc,riemannZeta_conj,norm_inv,norm_inv,norm_conj]
    rw [eq]
    apply h.trans
    change (B*L z)^5≤C*(1+L z)^5
    rw [mul_pow]; exact mul_le_mul (le_max_right ..) (pow_le_pow_left₀ (lp z).le (by linarith) _) (pow_nonneg (lp z).le _) (by linarith)
  by_cases hr : 2≤z.re
  · have ne : z≠1 := by intro h; simp [h] at hr
    rw [reciprocal_agrees ne]
    conv_lhs => rw [← Complex.re_add_im z]
    apply (Salt.SW.norm_zeta_inv_cline_le (by linarith) z.im).trans
    exact (by linarith [one_div_le_one_div_of_le zero_lt_one (show 1≤z.re-1 by linarith)] : 1+1/(z.re-1)≤2).trans (two.trans lower)
  apply (hU z ⟨?_,hz⟩).trans ((le_max_right 2 U).trans ((le_max_left ..).trans lower))
  rw [mem_closedBall_zero_iff]
  have dl : d≤L z := (min_le_right ..).trans (ll z)
  have re0 : 0≤z.re := by change 1-d/L z≤z.re at hz; linarith [(div_le_one (lp z)).mpr dl]
  have h := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg re0] at h; linarith

end Levinson.Young

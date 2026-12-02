import Stage6Check
noncomputable section
set_option autoImplicit false
open MeromorphicOn Complex Metric Set Filter Ingham Real
open scoped Topology BigOperators
namespace InghamFinish

theorem cleared_value {z : ℂ} (hz : z≠1) : riemannZeta₁ z=(z-1)*riemannZeta z := by
  rw [riemannZeta_eq_inv_sub_mul hz];field_simp

theorem cleared_order {z : ℂ} (hz : z≠1) :
    analyticOrderNatAt riemannZeta₁ z=analyticOrderNatAt riemannZeta z := by
  have eq : riemannZeta₁ =ᶠ[𝓝 z] (fun s : ℂ => s-1)*riemannZeta := by
    filter_upwards [eventually_ne_nhds hz] with s hs using cleared_value hs
  have a : AnalyticAt ℂ (fun s : ℂ => s-1) z := analyticAt_id.sub analyticAt_const
  unfold analyticOrderNatAt
  rw [analyticOrderAt_congr eq,analyticOrderAt_mul a (analyticOn_riemannZeta z hz),
    a.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hz),zero_add]

def center (n : ℕ) : ℂ := 2+((n:ℝ)+1/2:ℝ)*I

theorem disk_cover {z : ℂ} {n : ℕ} (hx : 1/2≤z.re) (hx' : z.re≤1)
    (hn : (n:ℝ)≤z.im) (hn' : z.im≤n+1) : z∈closedBall (center n) (13/8) := by
  rw [mem_closedBall,dist_eq_norm]
  have hx2 : (z.re-2)^2≤(3/2:ℝ)^2 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤z.re-1/2 by linarith) (show z.re-7/2≤0 by linarith)]
  have hy2 : (z.im-(n+1/2))^2≤(1/2:ℝ)^2 := by nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hn) (sub_nonpos.mpr hn')]
  have sq := Complex.sq_norm (z-center n)
  simp only [normSq_apply,sub_re,sub_im,center,add_re,add_im,re_ofNat,im_ofNat,mul_I_re,mul_I_im,ofReal_re,ofReal_im,neg_zero,add_zero,zero_add] at sq
  unfold center
  nlinarith

theorem disk_estimate {T : ℝ} (ht : 2≤T) (n : ℕ) (hn : (n:ℝ)≤T) (S : Finset ℂ)
    (hS : ∀ z∈S, z∈closedBall (center n) (13/8) ∧ z≠1) :
    (∑ z ∈ S,(analyticOrderNatAt riemannZeta z:ℝ)) ≤ Real.log (400*T^2)/Real.log (14/13) := by
  classical
  let c := center n
  let y := (n:ℝ)+1/2
  have yp : 0≤y := by dsimp [y];positivity
  have hc : c.re=2 := by simp [c,center]
  have nc : c≠1 := by intro h; have := congrArg re h; rw [hc,one_re] at this;norm_num at this
  have lower : 1/4≤‖riemannZeta₁ c‖ := by
    have hζ := (right_zeta_lower y).trans (re_le_norm _)
    have d := re_le_norm (c-1)
    rw [sub_re,hc,one_re] at d
    rw [cleared_value nc,norm_mul]
    change 1/4≤‖c-1‖*‖riemannZeta c‖
    exact (show 1/4≤‖riemannZeta c‖ from hζ).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
  have upper (z : ℂ) (hz : z∈sphere c (7/4)) : ‖riemannZeta₁ z‖≤100*T^2 := by
    have hz' : ‖z-c‖=7/4 := by simpa [mem_sphere,dist_eq_norm] using hz
    have rebd := (abs_le.mp (abs_re_le_norm (z-c))).1
    rw [sub_re,hc,hz'] at rebd
    have cn : ‖c‖≤2+y := by
      change ‖(2:ℂ)+(y:ℂ)*I‖≤_
      simpa [abs_of_nonneg yp] using norm_add_le (2:ℂ) ((y:ℂ)*I)
    have nz := norm_add_le (z-c) c
    rw [sub_add_cancel,hz'] at nz
    have zbd : ‖z‖≤4*T := by dsimp [y] at cn;linarith
    apply (quarter_growth z (by linarith)).trans
    nlinarith [mul_le_mul zbd (show 1+(‖z‖+1)*4≤25*T by linarith) (by positivity) (by positivity)]
  let D := MeromorphicOn.divisor riemannZeta₁ (closedBall c (13/8))
  have analytic : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c (13/8)) := fun z _ => differentiable_riemannZeta₁.analyticAt z
  have fin := D.finiteSupport (isCompact_closedBall ..)
  let U := S ∪ fin.toFinset
  have total : (∑ z ∈ S,(analyticOrderNatAt riemannZeta z:ℤ))≤∑ᶠ z,D z := by
    rw [finsum_eq_sum_of_support_subset (s:=U) (fun z => D z) (fun z hz => Finset.mem_union_right S (fin.mem_toFinset.mpr hz))]
    calc
      _ = ∑ z ∈ S,D z := by
        apply Finset.sum_congr rfl;intro z hz
        rw [← cleared_order (hS z hz).2,show D z= _ from AnalyticOnNhd.divisor_apply analytic (hS z hz).1]
        unfold analyticOrderNatAt
        cases analyticOrderAt riemannZeta₁ z using ENat.recTopCoe <;> simp
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left fun z _ _ => AnalyticOnNhd.divisor_nonneg analytic z
  have J := AnalyticOnNhd.sum_divisor_le (f:=riemannZeta₁) (c:=c) (r:=(13/8:ℝ)) (R:=(7/4:ℝ))
    (by norm_num) (by norm_num) (show 1≤100*T^2 by nlinarith [sq_nonneg (T-1)])
    (fun z _ => differentiable_riemannZeta₁.analyticAt z) (norm_pos_iff.mp (by linarith : 0<‖riemannZeta₁ c‖))
    (by simpa only [abs_of_pos (by norm_num : (0:ℝ)<7/4)] using upper)
  rw [abs_of_pos (show (0:ℝ)<13/8 by norm_num),
    show (7/4:ℝ)/(13/8)=14/13 by norm_num] at J
  have sum' : (∑ z ∈ S,(analyticOrderNatAt riemannZeta z:ℝ))≤(((∑ᶠ z,D z):ℤ):ℝ) := by exact_mod_cast total
  apply (sum'.trans J).trans
  apply div_le_div_of_nonneg_right _ (log_pos (by norm_num)).le
  apply log_le_log (by positivity)
  apply (div_le_iff₀ (by linarith : 0<‖riemannZeta₁ c‖)).mpr
  nlinarith [mul_le_mul_of_nonneg_left lower (sq_nonneg T)]
end InghamFinish

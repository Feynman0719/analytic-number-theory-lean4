import Recovery
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Set MeasureTheory Ingham Fourth Filter
namespace Gabriel
def logCost (t : ℝ) := max 0 (-Real.log t)
theorem cost_cont {e W : ℝ} (he : 0<e) (hW : e≤W) : ContinuousOn logCost (uIcc e W) := by
  rw [uIcc_of_le hW]
  have h : ContinuousOn (fun t : ℝ => -Real.log t) (Icc e W) :=
    (Real.continuousOn_log.mono fun t (ht : t∈Icc e W) => (he.trans_le ht.1).ne').neg
  unfold logCost
  fun_prop
theorem logCost_integral {e W : ℝ} (he : 0<e) (he' : e≤1) (hW : 1≤W) :
    (∫ t in e..W, logCost t)≤1 := by
  have h := intervalIntegral.integral_add_adjacent_intervals (μ:=volume) (cost_cont he he').intervalIntegrable
    (cost_cont zero_lt_one hW).intervalIntegrable
  have lo : (∫ t in e..1, logCost t)=-(∫ t in e..1,Real.log t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr; intro t ht;rw [uIcc_of_le he'] at ht
    exact max_eq_right (neg_nonneg.mpr (Real.log_nonpos (he.le.trans ht.1) ht.2))
  have hi : (∫ t in (1:ℝ)..W, logCost t)=0 := by
    apply intervalIntegral.integral_zero_ae; exact .of_forall (fun t ht => by
      rw [uIoc_of_le hW] at ht
      exact max_eq_left (neg_nonpos.mpr (Real.log_nonneg ht.1.le)))
  rw [← h,hi,lo,integral_log];simp only [Real.log_one,mul_zero,zero_sub,add_zero]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos he.le (Real.log_nonpos he.le he')]
theorem log_one_sq {y p : ℝ} (hy : 0≤y) (hp : 1≤p) (hp' : p≤2) :
    Real.log (1+y^2)≤3*y^p := by
  rcases le_total y 1 with u|u
  · have b : y^(2:ℝ)≤y^p := Real.rpow_le_rpow_of_exponent_ge' hy u (by linarith) hp'
    rw [Real.rpow_two] at b
    linarith [Real.log_le_sub_one_of_pos (show 0<1+y^2 by positivity),Real.rpow_nonneg hy p]
  · have h : 0<y := by linarith
    have m : Real.log (1+y^2)≤Real.log (2*y^2) := Real.log_le_log (by positivity) (by nlinarith [sq_nonneg (y-1)])
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at m
    have b := Real.rpow_le_rpow_of_exponent_le u hp
    rw [Real.rpow_one] at b
    norm_num1 at m
    linarith [Real.log_le_sub_one_of_pos h, Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
theorem pointwise_cost (X : ℕ) {x e t T p : ℝ} (hx : 1/2≤x) (hx' : x≤3/2) (he : 0<e) (he' : e≤1)
    (hT : 2≤T) (ht : t∈Icc e (T+e)) (hp : 1≤p) (hp' : p≤2) :
    Real.log ‖detector (mollifier X) (line x t)‖ ≤
      2*logCost t+3*(2*3^6:ℝ)^p*‖localized X (T+2) (line x t)‖^p := by
  let u := min t 1
  have ht' := he.trans_le ht.1
  have up : 0<u := lt_min ht' zero_lt_one
  have u₁ : u≤1 := min_le_right .. 
  have eu : e≤u := le_min ht.1 he'
  have hmin : poleFactor x u ≤ 2/u := by
    let s := line x u
    have hu : u≤‖s-1‖ := by simpa [s,line] using im_le_norm (s-1)
    have hn : ‖s‖≤‖s-1‖+1 := by simpa only [sub_add_cancel,norm_one] using norm_add_le (s-1) 1
    apply (div_le_div_iff₀ (up.trans_le hu) up).mpr
    calc
      _ ≤ (‖s-1‖+1)*u := mul_le_mul_of_nonneg_right hn up.le
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left u₁ (norm_nonneg (s-1))]
  have am := recover_point X hx hx' up u₁ hT (show t∈Icc u (T+u) from ⟨min_le_left ..,by linarith [ht.2]⟩)
  let y := (2*3^6:ℝ)*‖localized X (T+2) (line x t)‖
  have yp : 0≤y := by dsimp [y];positivity
  have rbd : ‖remainderK X (line x t)‖ ≤ (1/u)*y := by
    apply am.trans
    calc
      _ ≤ (3^6*(2/u))*‖localized X (T+2) (line x t)‖ := by gcongr
      _ = _ := by dsimp [y];ring
  have db : ‖detector (mollifier X) (line x t)‖≤(1/u)^2*(1+y^2) := by
    rw [detector_eq_one_sub_sq]
    apply (norm_sub_le ..).trans
    rw [norm_one,norm_pow]
    have b := pow_le_pow_left₀ (norm_nonneg _) rbd 2
    have a := one_le_pow₀ ((one_le_div up).mpr u₁) (n:=2)
    rw [mul_pow] at b; linarith
  have c : Real.log (1/u)=logCost t := by
    rw [one_div,Real.log_inv]
    rcases le_total t 1 with h|h
    · rw [show u=t from min_eq_left h,logCost,max_eq_right (neg_nonneg.mpr (Real.log_nonpos ht'.le h))]
    · rw [show u=1 from min_eq_right h,logCost,max_eq_left (neg_nonpos.mpr (Real.log_nonneg h)),Real.log_one,neg_zero]
  have ypos : y^p=(2*3^6:ℝ)^p*‖localized X (T+2) (line x t)‖^p := Real.mul_rpow (by positivity) (norm_nonneg _)
  by_cases z : ‖detector (mollifier X) (line x t)‖=0
  · rw [z,Real.log_zero]; unfold logCost;positivity
  · have m := Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm z)) db
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,c] at m
    have h := log_one_sq yp hp hp'
    rw [ypos] at h
    norm_num1 at m
    linarith
end Gabriel

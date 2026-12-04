import SourceErrors
namespace SplineGap
noncomputable section
open Real MeasureTheory
private theorem doubleExp {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/2) : exp t ≤ 1+2*t := by
  have h := Real.add_one_le_exp (-t)
  rw [Real.exp_neg, ←div_one (1:ℝ)] at h
  have hprod : (-t+1)*exp t ≤ 1 := by
    apply (le_div_iff₀ (Real.exp_pos t)).mp
    simpa using h
  apply le_of_mul_le_mul_right (a := 1-t) _ (by linarith)
  nlinarith [mul_nonneg ht (show 0 ≤ 1-2*t by linarith)]

theorem exteriorMajorant {u Y L : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 0.00000002)
    (hY : 0 ≤ Y) (hYu : Y*u ≤ 0.000001) (hL : 42 ≤ L) :
    4*(1+radius*u/L)*exp (3*radius*u/2)*(Y*T+riseBound) ≤
      4*Y*T+exteriorError := by
  have hR : 0 ≤ radius := by norm_num [radius]
  have hr : 0 ≤ radius*u := mul_nonneg hR hu
  have hr' : radius*u ≤ 0.000001 := by unfold radius; linarith
  have hT : 0 ≤ T := integral_nonneg (fun _ => le_max_right _ _)
  have hB : 0 ≤ riseBound := by
    unfold riseBound
    have hi := intervalIntegral.integral_nonneg (μ := volume) (a := (1:ℝ)) (b := radius)
      (by norm_num [radius]) (fun t _ => le_max_right (deriv W t) 0)
    linarith [le_max_right (W 1) 0]
  have he := doubleExp (t := 3*(radius*u)/2) (by linarith) (by linarith)
  have hl : radius*u/L ≤ radius*u/42 := by
    apply div_le_div_of_nonneg_left hr (by norm_num) hL
  have hfac : (1+radius*u/L)*exp (3*radius*u/2) ≤ 1+4*(radius*u) := by
    rw [mul_assoc 3 radius u]
    calc
      _ ≤ (1+radius*u/42)*(1+2*(3*(radius*u)/2)) :=
        mul_le_mul (by linarith) he (exp_pos _).le (by positivity)
      _ ≤ _ := by nlinarith [mul_nonneg hr (show 0 ≤ 1-radius*u by linarith)]
  have hfull := mul_le_mul_of_nonneg_right hfac (add_nonneg (mul_nonneg hY hT) hB)
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hYu hT) hR
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu' hB) hR
  unfold exteriorError
  nlinarith only [hfull,ht,hb]

theorem powerMajorant {L : ℝ} (hL : 42 ≤ L) :
    4*(0.692:ℝ)*(L+1)^2*(1+2*radius*L)*exp (-L/2) ≤ 0.0021 := by
  let t := L-42
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have e : 1+t/42 ≤ exp (t/6) := by linarith [add_one_le_exp (t/6)]
  have h1 : L+1 ≤ 43*exp (t/6) := by dsimp [t] at e; linarith
  have h2 : 1+2*radius*L ≤ (1+84*radius)*exp (t/6) := by dsimp [t,radius] at *; linarith
  have ha := mul_le_mul (pow_le_pow_left₀ (by linarith : 0 ≤ L+1) h1 2) h2
    (show 0 ≤ 1+2*radius*L by unfold radius; linarith) (sq_nonneg _)
  have he21 : (1300000000:ℝ) ≤ exp 21 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71828)
      (show (2.71828:ℝ) ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 21
    rw [←Real.exp_nat_mul] at hh
    norm_num at hh ⊢
    linarith
  have identity : exp (t/6)^3 * exp (-L/2) = (exp 21)⁻¹ := by
    rw [←Real.exp_nat_mul, ←Real.exp_add, ←Real.exp_neg]
    congr 1
    dsimp [t]; ring
  have hh := mul_le_mul_of_nonneg_right ha (exp_pos (-L/2)).le
  have hcap : (exp 21)⁻¹ ≤ 1/1300000000 :=
    by simpa only [one_div] using inv_anti₀ (by norm_num : (0:ℝ)<1300000000) he21
  calc
    _ ≤ 4*0.692*(43^2*(1+84*radius))*(exp (t/6)^3*exp (-L/2)) := by nlinarith only [hh]
    _ ≤ _ := by rw [identity]; unfold radius; linarith
end
end SplineGap

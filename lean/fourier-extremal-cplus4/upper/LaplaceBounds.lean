import Scales
open Real MeasureTheory
noncomputable section
namespace SplineGap
def scaleA (x : ℝ) := x*exp (scaleU x)
def laplaceW (w : ℝ) := ∫ t, W t*exp (w*t)
def trivialTerm (x : ℝ) (n : ℕ) :=
  let j : ℝ := (n:ℝ)+1
  (scaleA x)^(-2*j-1/2)*laplaceW (-(2*j+1/2)*scaleU x)

theorem weightedIntegral {f : ℝ → ℝ} (hf : Continuous f) :
    Integrable (fun t => W t*f t) := by
  apply (W_continuous.mul hf).integrable_of_hasCompactSupport
  have h : HasCompactSupport W := HasCompactSupport.of_support_subset_isCompact isCompact_Icc W_support
  exact h.mul_right (f' := f)
theorem laplaceIntegrable (w : ℝ) : Integrable (fun t => W t*exp (w*t)) :=
  weightedIntegral (Real.continuous_exp.comp (continuous_const.mul continuous_id))

private theorem firstMoment (w : ℝ) : (∫ t, W t*(w*t)) = 0 := by
  have h := integral_neg_eq_self (fun t : ℝ => W t*(w*t)) (μ := volume)
  simp_rw [W_even,mul_neg,integral_neg] at h
  linarith

theorem mainEstimate {x : ℝ} (hx : X≤x) :
    scaleY x*F 0 ≤ scaleY x*laplaceW (scaleU x/2)+mainError (scaleY x) (scaleU x) := by
  obtain ⟨hu,hu',hY,_,_,_,_⟩ := scaleEstimates hx
  let w := scaleU x/2
  let A := (radius*w)^2
  have hw : 0≤w := by dsimp [w]; positivity
  have hrw : radius*w ≤ 1 := by dsimp [w,radius]; linarith
  have hf (t : ℝ) : W t - W t*exp (w*t) + W t*(w*t) ≤ |W t| *A := by
    by_cases h : W t=0
    · simp [h]
    have hrt : |t| ≤ radius := abs_le.mpr (W_support (Function.mem_support.mpr h))
    have ht : |w*t| ≤ radius*w := by rw [abs_mul,abs_of_nonneg hw,mul_comm radius]; exact mul_le_mul_of_nonneg_left hrt hw
    have hrem := Real.abs_exp_sub_one_sub_id_le (ht.trans hrw)
    have hq : (w*t)^2 ≤ A := by
      unfold A
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
    calc
      _ = -(W t*(exp (w*t)-1-w*t)) := by ring
      _ ≤ |W t*(exp (w*t)-1-w*t)| := neg_le_abs _
      _ ≤ _ := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hrem.trans hq) (abs_nonneg _)
  have hwm := weightedIntegral (f := fun t : ℝ => w*t) (continuous_const.mul continuous_id)
  have ih := integral_mono ((W_integrable.sub (laplaceIntegrable w)).add hwm) (W_integrable.abs.mul_const A) hf
  simp only [Pi.add_apply,Pi.sub_apply] at ih
  rw [integral_add (f := fun t : ℝ => W t - W t*exp (w*t)) (W_integrable.sub (laplaceIntegrable w)) hwm,integral_sub W_integrable (laplaceIntegrable w),firstMoment,integral_mul_const] at ih
  have h0 : F 0 = ∫ t, W t := by simp [F]
  have ih' : F 0 - laplaceW w ≤ wZero*A := by simpa [h0,laplaceW,wZero] using ih
  have a := mul_le_mul_of_nonneg_left ih' hY
  unfold mainError
  dsimp [w,A] at a
  nlinarith only [a]

private theorem trivialTermAbs {x : ℝ} (hx : X≤x) (n : ℕ) :
    |trivialTerm x n| ≤ wZero*((1/4:ℝ)^n) := by
  have hx' : 0 < x := lt_of_lt_of_le (by norm_num [X]) hx
  have ha : 0<scaleA x := mul_pos hx' (exp_pos _)
  obtain ⟨hu,_,_,_,_,_,hb⟩ := scaleEstimates hx
  let k : ℝ := 2*((n:ℝ)+1)+1/2
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hscalar : 0 ≤ (scaleA x)^(-k) := Real.rpow_nonneg ha.le _
  have ib (t : ℝ) : |(scaleA x)^(-k)*(W t*exp (-k*scaleU x*t))| ≤ |W t| *(1/4:ℝ)^n := by
    by_cases h : W t=0
    · simp [h]
    have hrt := (W_support (Function.mem_support.mpr h)).1
    have hscale : 2 ≤ scaleA x*exp (scaleU x*t) := by
      apply hb.trans
      unfold scaleB scaleA
      rw [mul_assoc,←exp_add]
      apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) hx'.le
      unfold radius
      nlinarith only [mul_le_mul_of_nonneg_left hrt hu.le]
    have hi : (scaleA x)^(-k)*exp (-k*scaleU x*t) ≤ (1/4:ℝ)^n := by
      rw [show -k*scaleU x*t = (scaleU x*t)*(-k) by ring,Real.exp_mul,
        ←Real.mul_rpow ha.le (exp_pos _).le]
      calc
        _ ≤ (2:ℝ)^(-k) := Real.rpow_le_rpow_of_nonpos (by norm_num) hscale (by linarith)
        _ ≤ (2:ℝ)^(-((n:ℝ)*2)) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by dsimp [k]; linarith)
        _ = _ := by rw [Real.rpow_neg (by norm_num),mul_comm (n:ℝ),Real.rpow_mul (by norm_num),Real.rpow_natCast]; norm_num; rw [one_div,inv_pow]
    rw [abs_mul,abs_mul,abs_of_nonneg hscalar,abs_of_pos (exp_pos _)]
    nlinarith only [mul_le_mul_of_nonneg_left hi (abs_nonneg (W t))]
  have il := (laplaceIntegrable (-k*scaleU x)).const_mul ((scaleA x)^(-k))
  have ib' := integral_mono il.abs (W_integrable.abs.mul_const ((1/4:ℝ)^n)) ib
  have hh := norm_integral_le_integral_norm (μ := volume) (fun t : ℝ => (scaleA x)^(-k)*(W t*exp (-k*scaleU x*t)))
  simp only [Real.norm_eq_abs] at hh
  rw [integral_const_mul] at hh
  rw [integral_mul_const] at ib'
  dsimp [trivialTerm,laplaceW,wZero,k] at *
  convert hh.trans ib' using 1; congr 3; ring

theorem trivialSum {x : ℝ} (hx : X≤x) : Summable (trivialTerm x) := by
  apply Summable.of_norm_bounded (g := fun n : ℕ => wZero*(1/4:ℝ)^n)
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num)).mul_left _)
  simpa only [Real.norm_eq_abs] using trivialTermAbs hx

theorem trivialContribution {x : ℝ} (hx : X≤x) :
    scaleU x*(∑' n, trivialTerm x n) ≤ 0.000001 := by
  obtain ⟨hu,hu',_,_,_,_,_⟩ := scaleEstimates hx
  have hg := (summable_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/4) (by norm_num)).mul_left wZero
  have he := (trivialSum hx).tsum_le_tsum (fun n => (le_abs_self _).trans (trivialTermAbs hx n)) hg
  rw [tsum_mul_left,tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at he
  have hw : wZero ≤ 1.004 := by unfold wZero; linarith [norm0Bound]
  have h : (∑' n, trivialTerm x n) ≤ 2 := by norm_num at he; linarith
  linarith [mul_le_mul_of_nonneg_left h hu.le]
end SplineGap

import Density
import Nodes
open MeasureTheory Real Set FourierTransform Asymptotics Filter
open scoped Topology
noncomputable section
namespace SplineGap.Dual
theorem tentValue (x : ℝ) : spline 1 x = max (1-|x|) 0 := by
  rw [show (1:ℕ)=0+1 by decide,splineWindow,intervalIntegral.integral_of_le (by linarith),
    ←integral_Icc_eq_integral_Ioc]
  simp only [spline,box]
  rw [setIntegral_indicator measurableSet_Icc,Icc_inter_Icc, setIntegral_const]
  simp only [Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal',smul_eq_mul,mul_one]
  congr 1
  rcases le_total x 0 with h|h
  · rw [abs_of_nonpos h,min_def,max_def]; split_ifs <;> linarith
  · rw [abs_of_nonneg h,min_def,max_def]; split_ifs <;> linarith

def wavelet (v t : ℝ) := (S t:ℂ)^2 * phase (2*π*v) t
private theorem waveNorm (v t : ℝ) : ‖wavelet v t‖=|sinc (π*t)|^2 := by simp [wavelet,S,phaseNorm]
private theorem decay (v : ℝ) : wavelet v =O[cocompact ℝ] (fun x => |x|^(-2:ℝ)) := by
  apply Asymptotics.IsBigO.of_bound 1
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop (1:ℝ)] with x hx
  rw [waveNorm,one_mul]
  have h : 0 < |x| := by rw [Real.norm_eq_abs] at hx; linarith
  have hb : |sinc (π*x)|≤|x|⁻¹ := by
    rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero (abs_pos.mp h)),abs_div,abs_mul,abs_of_pos pi_pos]
    apply (div_le_iff₀ (mul_pos pi_pos h)).2
    calc
      _ ≤ 1 := abs_sin_le_one _
      _ ≤ _ := by field_simp; nlinarith [pi_gt_three,h]
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (abs_nonneg x) _),Real.rpow_neg (abs_nonneg _)]
  norm_num [←inv_pow]
  simpa [←abs_inv] using pow_le_pow_left₀ (abs_nonneg _) hb 2

private theorem waveInt (v : ℝ) : Integrable (wavelet v) := by
  apply ((integrable_inv_one_add_sq.comp_mul_left' pi_ne_zero).const_mul 2).mono' (by unfold wavelet S phase; fun_prop)
  filter_upwards with x
  rw [waveNorm]
  change |sinc (π*x)|^2 ≤ 2*(1+(π*x)^2)⁻¹
  rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
  have ha := abs_sinc_le_one (π*x)
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) ha 2
  have h₂ : |sinc (π*x)|^2*(π*x)^2 ≤ 1 := by
    by_cases h : π*x=0
    · simp [h]
    rw [sq_abs,sinc_of_ne_zero h,←mul_pow,div_mul_cancel₀ _ h]
    nlinarith [sq_abs (sin (π*x)),pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_one (π*x)) 2]
  nlinarith only [h₁,h₂]

theorem waveFourier (v y : ℝ) : 𝓕 (wavelet v) y = (spline 1 (y-v):ℂ) := by
  have hi : Integrable (fun t : ℝ => spline 1 (t-v)) := by
    simpa only [sub_eq_add_neg] using (splineIntegrable 1).comp_add_right (-v)
  apply forwardOfInverse (w := fun t => (spline 1 (t-v):ℂ))
    hi.ofReal
    (waveInt v) (Complex.continuous_ofReal.comp ((splineContinuous 0).comp (continuous_id.sub continuous_const)))
  ext1 t
  rw [Real.fourierInv_eq_fourier_neg,←show -(2*π*t)/(2*π) = -t by field_simp,←momentFourier]
  unfold moment
  rw [←integral_add_right_eq_self _ v]
  simp only [phaseAdd,add_sub_cancel_right]
  simp_rw [mul_right_comm (phase (2*π*t) _) (phase (2*π*t) v)]
  rw [integral_mul_const]
  change moment (spline 1) (2*π*t)*phase (2*π*t) v = _
  rw [momentSpline]
  unfold wavelet S phase
  rw [show 2*π*t/2=π*t by ring,show 2*π*t*v=2*π*v*t by ring]

theorem sampledWave (a v : ℝ) :
    (∑' l : ℤ, wavelet v (a+l)) =
      (1-Int.fract v : ℝ) * fourier ⌊v⌋ (a:UnitAddCircle) +
      (Int.fract v : ℝ) * fourier (⌊v⌋+1) (a:UnitAddCircle) := by
  let m := ⌊v⌋
  have hm : (m:ℝ) ≤ v := Int.floor_le _
  have hv : v < (m:ℝ)+1 := Int.lt_floor_add_one _
  have off (j : ℤ) (h : j ∉ ({m,m+1}:Finset ℤ)) : 𝓕 (wavelet v) (j:ℝ) = 0 := by
    rw [waveFourier,tentValue]
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at h
    have hj : j≤m-1 ∨ m+2≤j := by omega
    have ha : 1 ≤ |(j:ℝ)-v| := by
      rcases hj with hj|hj
      · have := (Int.cast_le (R := ℝ)).mpr hj; push_cast at this; linarith [neg_le_abs ((j:ℝ)-v)]
      · have := (Int.cast_le (R := ℝ)).mpr hj; push_cast at this; linarith [le_abs_self ((j:ℝ)-v)]
    simp [max_eq_right (by linarith : 1-|(j:ℝ)-v|≤0)]
  have hsum : Summable (fun j : ℤ => 𝓕 (wavelet v) (j:ℝ)) := summable_of_ne_finset_zero (s := {m,m+1}) off
  have e := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable
    (show Continuous (wavelet v) by unfold wavelet S phase; fun_prop) (by norm_num : (1:ℝ)<2) (decay v) hsum a
  rw [tsum_eq_sum (f := fun j : ℤ => 𝓕 (wavelet v) (j:ℝ) * fourier j (a:UnitAddCircle)) (s := {m,m+1}) (fun j hj => by rw [off j hj,zero_mul])] at e
  rw [e,Finset.sum_insert (by simp),Finset.sum_singleton,waveFourier,waveFourier,tentValue,tentValue]
  simp only [Int.cast_add,Int.cast_one,abs_of_nonpos (sub_nonpos.mpr hm),abs_of_nonneg (sub_nonneg.mpr hv.le)]
  rw [max_eq_left (by linarith : 0≤1- -((m:ℝ)-v)),max_eq_left (by linarith : 0≤1-((m:ℝ)+1-v))]
  simp only [Int.fract,m]
  push_cast
  ring
end SplineGap.Dual

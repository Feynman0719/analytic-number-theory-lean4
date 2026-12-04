module
public import W8CostMachin
@[expose] public section
noncomputable section
open Real MeasureTheory Finset W8Cost
namespace PCMachin
set_option maxHeartbeats 4000000
theorem pi_lower : 3.14159265358979323846 < π := by
  have hc : Continuous (fun x : ℝ => 1/(1+x^2)) :=
    (continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).div (by fun_prop : Continuous (fun x : ℝ => 1+x^2)) (fun x => by positivity)
  have hc' : ∀ n, Continuous (atanIntegrand n) := by intro n; unfold atanIntegrand; fun_prop
  have ha := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1/5) (by norm_num)
    ((hc' 16).intervalIntegrable _ _) (hc.intervalIntegrable _ _) (fun x _ => by
      apply (le_div_iff₀ (show 0 < 1+x^2 by positivity)).2
      norm_num [atanIntegrand, Finset.sum_range_succ]
      nlinarith only [sq_nonneg (x^16)])
  have hb := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1/239) (by norm_num)
    (hc.intervalIntegrable _ _) ((hc' 5).intervalIntegrable _ _) (fun x _ => by
      apply (div_le_iff₀ (show 0 < 1+x^2 by positivity)).2
      norm_num [atanIntegrand, Finset.sum_range_succ]
      nlinarith only [sq_nonneg (x^5)])
  rw [atanPolynomial,integral_one_div_one_add_sq] at ha
  rw [atanPolynomial,integral_one_div_one_add_sq] at hb
  norm_num [Finset.sum_range_succ] at ha hb
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  linarith only [ha,hb,hm]

theorem pi_upper : π < 3.14159265358979323847 := by
  have hc : Continuous (fun x : ℝ => 1/(1+x^2)) :=
    (continuous_const : Continuous (fun _ : ℝ => (1:ℝ))).div (by fun_prop : Continuous (fun x : ℝ => 1+x^2)) (fun x => by positivity)
  have hc' : ∀ n, Continuous (atanIntegrand n) := by intro n; unfold atanIntegrand; fun_prop
  have ha := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1/5) (by norm_num)
    (hc.intervalIntegrable _ _) ((hc' 17).intervalIntegrable _ _) (fun x _ => by
      apply (div_le_iff₀ (show 0 < 1+x^2 by positivity)).2
      norm_num [atanIntegrand, Finset.sum_range_succ]
      nlinarith only [sq_nonneg (x^17)])
  have hb := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1/239) (by norm_num)
    ((hc' 6).intervalIntegrable _ _) (hc.intervalIntegrable _ _) (fun x _ => by
      apply (le_div_iff₀ (show 0 < 1+x^2 by positivity)).2
      norm_num [atanIntegrand, Finset.sum_range_succ]
      nlinarith only [sq_nonneg (x^6)])
  rw [atanPolynomial,integral_one_div_one_add_sq] at ha
  rw [atanPolynomial,integral_one_div_one_add_sq] at hb
  norm_num [Finset.sum_range_succ] at ha hb
  have hm := Real.four_mul_arctan_inv_5_sub_arctan_inv_239
  linarith only [ha,hb,hm]

end PCMachin
end

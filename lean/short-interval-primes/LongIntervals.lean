import Mathlib.NumberTheory.LSeries.WeakPNT
set_option autoImplicit false
open Filter Real Chebyshev Asymptotics
open scoped Topology
namespace ShortPrimes
theorem long_intervals {b : ℝ} (hb : 1≤b) :
    Tendsto (fun x : ℝ => (psi (x+x^b)-psi x)/x^b) atTop (𝓝 1) := by
  have dom : ∀ᶠ x : ℝ in atTop, x≤x^b := by
    filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
    simpa using rpow_le_rpow_of_exponent_le hx hb
  have top : Tendsto (fun x : ℝ => x+x^b) atTop atTop := by
    apply tendsto_atTop_mono' atTop _ tendsto_id
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx using le_add_of_nonneg_right (rpow_nonneg hx _)
  have eqv : (fun x : ℝ => psi (x+x^b)-psi x) ~[atTop] (fun x => x^b) := by
    apply IsLittleO.of_bound
    intro c hc
    have bound := isEquivalent_psi_id.bound (show 0<c/4 by linarith)
    filter_upwards [bound,top.eventually bound,dom,eventually_ge_atTop (1:ℝ)] with x h k d hx
    have p := rpow_pos_of_pos (show 0<x by linarith) b
    change ‖psi x-x‖≤c/4*‖x‖ at h
    change ‖psi (x+x^b)-(x+x^b)‖≤c/4*‖x+x^b‖ at k
    rw [Real.norm_of_nonneg (by linarith : 0≤x)] at h
    rw [Real.norm_of_nonneg (by linarith : 0≤x+x^b)] at k
    change ‖psi (x+x^b)-psi x-x^b‖≤c*‖x^b‖
    rw [Real.norm_of_nonneg p.le,show psi (x+x^b)-psi x-x^b=(psi (x+x^b)-(x+x^b))-(psi x-x) by ring]
    apply (norm_sub_le ..).trans
    nlinarith only [h,k,mul_le_mul_of_nonneg_left d hc.le,mul_nonneg hc.le p.le]
  apply (isEquivalent_iff_tendsto_one ?_).mp eqv
  filter_upwards [eventually_gt_atTop (0:ℝ)] with x hx using (rpow_pos_of_pos hx b).ne'
end ShortPrimes

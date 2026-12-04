import Inverse
import Period
import Support
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Fourier.PoissonSummation
open MeasureTheory Real Set FourierTransform Asymptotics Filter
open scoped Topology
noncomputable section
namespace SplineGap

def densityKernel (x : ℝ) : ℂ := (sinc (π*x):ℂ)^14
theorem densityInverse (x : ℝ) : 𝓕⁻ (fun t => (spline 13 t:ℂ)) x = densityKernel x := by
  rw [Real.fourierInv_eq_fourier_neg]
  have h := momentFourier (spline 13) (2*π*x)
  rw [show -(2*π*x)/(2*π) = -x by field_simp] at h
  rw [←h,momentSpline,show 2*π*x/2 = π*x by ring]
  rfl

theorem kernelFourier (x : ℝ) : 𝓕 densityKernel x = (spline 13 x:ℂ) := by
  have hi : Integrable (fun t : ℝ => sinc (π*t)^14) := integrableSincPower.comp_mul_left' pi_ne_zero
  have hc : Integrable (fun t : ℝ => ((sinc (π*t)^14:ℝ):ℂ)) := hi.ofReal
  have hI : Integrable densityKernel := by
    unfold densityKernel
    simpa only [Complex.ofReal_pow] using hc
  exact forwardOfInverse (w := fun t => (spline 13 t:ℂ)) (g := densityKernel)
    (splineIntegrable 13).ofReal hI (Complex.continuous_ofReal.comp (splineContinuous 12))
    (funext densityInverse) x

private theorem kDecay : densityKernel =O[cocompact ℝ] (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  apply IsBigO.of_bound 1
  filter_upwards [(tendsto_norm_cocompact_atTop (E := ℝ)).eventually_ge_atTop (1:ℝ)] with x hx
  change 1 ≤ ‖x‖ at hx
  rw [Real.norm_eq_abs] at hx
  have hx' : x ≠ 0 := by intro e; norm_num [e] at hx
  have hpow := pow_le_pow_of_le_one (abs_nonneg (sinc (π*x))) (abs_sinc_le_one _) (by decide : 2 ≤ 14)
  have hbound : |sinc (π*x)| ≤ |x|⁻¹ := by
    rw [sinc_of_ne_zero (mul_ne_zero pi_ne_zero hx'),abs_div]
    apply (div_le_iff₀ (abs_pos.mpr (mul_ne_zero pi_ne_zero hx'))).2
    rw [abs_mul,abs_of_pos pi_pos]
    calc
      _ ≤ 1 := abs_sin_le_one _
      _ ≤ |x|⁻¹*(π*|x|) := by field_simp; nlinarith [pi_gt_three,abs_pos.mpr hx']
  calc
    ‖densityKernel x‖ = |sinc (π*x)|^14 := by simp [densityKernel]
    _ ≤ |x|⁻¹^2 := hpow.trans (pow_le_pow_left₀ (abs_nonneg _) hbound _)
    _ = _ := by rw [Real.rpow_neg (abs_nonneg _),show (2:ℝ)=(2:ℕ) by norm_num, Real.rpow_natCast]; simp [inv_pow]

def lattice : Finset ℤ := Finset.Icc (-7) 7
private theorem offLattice {n : ℤ} (hn : n ∉ lattice) : spline 13 (n:ℝ) = 0 := by
  by_contra h
  obtain ⟨ha,hb⟩ := splineSupport 13 (a := (n:ℝ)) h
  norm_num at ha hb
  exact hn (Finset.mem_Icc.mpr ⟨by exact_mod_cast ha,by exact_mod_cast hb⟩)
theorem densityFinite (θ : ℝ) :
    D θ = ∑ j ∈ lattice, spline 13 (j:ℝ) * cos ((j:ℝ)*θ) := by
  let v := θ/(2*π)
  have hc : Continuous densityKernel := by unfold densityKernel; fun_prop
  have hs : Summable (fun n : ℤ => 𝓕 densityKernel (n:ℝ)) :=
    summable_of_ne_finset_zero (s := lattice) (fun n hn => by rw [kernelFourier,offLattice hn]; simp)
  have e := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hc (by norm_num : (1:ℝ)<2) kDecay hs v
  rw [tsum_eq_sum (s := lattice) (f := fun n : ℤ => 𝓕 densityKernel (n:ℝ) * fourier n (v : UnitAddCircle)) (fun n hn => by rw [kernelFourier,offLattice hn]; simp)] at e
  have hleft : (∑' n : ℤ, densityKernel (v+n)) = ((D θ):ℂ) := by
    simp only [D,v,densityKernel,← Complex.ofReal_pow,Complex.ofReal_tsum]
  rw [hleft] at e
  have hR := congrArg Complex.re e
  simp only [Complex.ofReal_re,Complex.re_sum,kernelFourier,fourier_coe_apply] at hR
  rw [hR]
  apply Finset.sum_congr rfl
  intro i _
  simp [Complex.mul_re,v]
  left
  rw [show 2*(π:ℂ)*Complex.I*(i:ℂ)*((θ:ℂ)/(2*(π:ℂ))) = (((i:ℝ)*θ:ℝ):ℂ)*Complex.I by
    push_cast
    field_simp [show (π:ℂ) ≠ 0 by exact_mod_cast pi_ne_zero]
,Complex.exp_ofReal_mul_I_re]
end SplineGap

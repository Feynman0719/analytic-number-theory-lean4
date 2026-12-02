import Explicit
noncomputable section
set_option autoImplicit false
open Complex MeasureTheory Filter Salt.MR ArithmeticFunction Set
open scoped Topology
namespace ShortPrimes

private theorem integral_abs_inv (U : ℝ) (hu : 0≤U) :
    ∫ t in -U..U, (1+|t|)⁻¹ = 2*Real.log (1+U) := by
  let g := fun t : ℝ => (1+|t|)⁻¹
  have cg : Continuous g := (continuous_const.add continuous_abs).inv₀ fun t => by change 1+|t|≠0; positivity
  have half : ∫ t in 0..U, g t = Real.log (1+U) := by
    have der (t : ℝ) (ht : t ∈ uIcc 0 U) :
        HasDerivAt (fun s : ℝ => Real.log (1+s)) (g t) t := by
      rw [uIcc_of_le hu] at ht
      have H := ((hasDerivAt_id t).const_add 1).log (by dsimp; linarith [ht.1])
      simpa [g, abs_of_nonneg ht.1, one_div] using H
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt der (cg.intervalIntegrable ..)
  have ref : (∫ t in -U..0, g t) = ∫ t in 0..U, g t := by
    simpa [g] using (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := U) g).symm
  change (∫ t in -U..U, g t) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 0)
      (cg.intervalIntegrable ..) (cg.intervalIntegrable ..),ref,half]; ring

/-- Uniform through the jump, including y=1. -/
theorem kernel_near_bound {y c U : ℝ} (hy : 0<y) (hc : 1≤c) (hu : 0≤U) :
    ‖perronContour y c U‖ ≤ 4*y^c*Real.log (1+U) := by
  let s := fun t : ℝ => (c:ℂ)+(t:ℂ)*I
  have re (t : ℝ) : (s t).re=c := by simp [s]
  have im (t : ℝ) : (s t).im=t := by simp [s]
  have sn (t : ℝ) : s t≠0 := fun h => by have H := re t; rw [h,zero_re] at H; linarith
  have sc : Continuous s := by dsimp [s]; fun_prop
  have pc : Continuous (fun t => pk y (s t)) :=
    ((continuous_const_cpow' (by exact_mod_cast hy.ne')).comp sc).div sc sn
  have major : Continuous (fun t : ℝ => (2*y^c)*(1+|t|)⁻¹) :=
    continuous_const.mul ((continuous_const.add continuous_abs).inv₀ fun t => by change 1+|t|≠0; positivity)
  rw [perronContour,norm_mul,norm_I,one_mul]
  apply (intervalIntegral.norm_integral_le_integral_norm (by linarith : -U≤U)).trans
  calc _ ≤ ∫ t in -U..U, (2*y^c)*(1+|t|)⁻¹ := by
          apply intervalIntegral.integral_mono_on (by linarith) (pc.norm.intervalIntegrable ..)
            (major.intervalIntegrable ..)
          intro t _
          change ‖pk y (s t)‖ ≤ _
          rw [pk,norm_div,norm_cpow_eq_rpow_re_of_pos hy,re,← div_eq_mul_inv]
          have r := re_le_norm (s t)
          have i := abs_im_le_norm (s t)
          rw [re] at r
          rw [im] at i
          apply (div_le_div_iff₀ (norm_pos_iff.mpr (sn t)) (by positivity)).mpr
          nlinarith [mul_nonneg (Real.rpow_pos_of_pos hy c).le (show 0≤2*‖s t‖-(1+|t|) by linarith)]
       _ = _ := by rw [intervalIntegral.integral_const_mul,integral_abs_inv U hu]; ring

theorem endpoint_term_bound {x c U : ℝ} (hx : 0<x) (hc : 1≤c) (hU : 0≤U)
    {n : ℕ} (hn : 0<n) :
    ‖scale*cutoffTerm x n - (vonMangoldt n:ℂ)*perronContour (x/n) c U‖ ≤
      vonMangoldt n * (‖scale‖+4*(x/n)^c*Real.log (1+U)) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,mul_add]
  apply add_le_add
  · rw [mul_comm (vonMangoldt n)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    unfold cutoffTerm
    split_ifs <;> simp [Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,vonMangoldt_nonneg]
  · exact mul_le_mul_of_nonneg_left (kernel_near_bound (div_pos hx hn') hc hU) vonMangoldt_nonneg
end ShortPrimes

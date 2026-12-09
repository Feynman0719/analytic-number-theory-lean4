import EpsteinRowError

section
open Real
open scoped UpperHalfPlane
namespace KroneckerLimit

set_option maxHeartbeats 800000 in
theorem lambert_log {q : ℂ} (hq : ‖q‖ < 1) :
    ∑' m : ℕ+, (q^(m:ℕ)/(1-q^(m:ℕ)) / m).re =
    -∑' k : ℕ+, log ‖1-q^(k:ℕ)‖ := by
  let f (m k : ℕ+) := q^((m:ℕ)*(k:ℕ)) / (m:ℂ)
  have hS : Summable (Function.uncurry f) := by
    have hgeom := (summable_prod_mul_pow 0 hq).norm
    apply Summable.of_norm_bounded (g := fun p : ℕ+ × ℕ+ ↦ ‖q^((p.1:ℕ)*(p.2:ℕ))‖)
      (by simpa using hgeom)
    intro p
    dsimp [Function.uncurry, f]
    rw [norm_div]
    apply div_le_self (norm_nonneg _)
    simpa using (show (1:ℝ) ≤ (p.1:ℕ) by exact_mod_cast p.1.2)
  have hr (m : ℕ+) : ‖q^(m:ℕ)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq m.2.ne'
  have hrow (m : ℕ+) : ∑' k : ℕ+, f m k = q^(m:ℕ)/(1-q^(m:ℕ)) / m := by
    simp only [f, pow_mul, tsum_div_const, tsum_pnat_eq_tsum_succ,
      pow_succ, tsum_mul_right, tsum_geometric_of_norm_lt_one (hr m)]
    ring
  have hcol (k : ℕ+) : ∑' m : ℕ+, f m k = -Complex.log (1-q^(k:ℕ)) := by
    change ∑' m : ℕ+, (fun n : ℕ ↦ q^(n*(k:ℕ))/(n:ℂ)) m = _
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ q^(n*(k:ℕ))/(n:ℂ))]
    convert (Complex.hasSum_taylorSeries_neg_log' (hr k)).tsum_eq using 1
    congr 1; ext n
    rw [mul_comm, pow_mul]
    push_cast
    rfl
  have hs : Summable (fun m ↦ ∑' k, f m k) := hS.prod
  have hsc : Summable (fun k ↦ ∑' m, f m k) := hS.prod_symm.prod
  calc
    _ = (∑' m : ℕ+, ∑' k : ℕ+, f m k).re := by rw [Complex.re_tsum hs]; simp_rw [hrow]
    _ = (∑' k : ℕ+, ∑' m : ℕ+, f m k).re := congrArg Complex.re hS.tsum_comm.symm
    _ = _ := by
      rw [Complex.re_tsum hsc]
      simp_rw [hcol, Complex.neg_re, Complex.log_re]
      rw [tsum_neg]

end KroneckerLimit
end

section
open Real MeasureTheory
open scoped UpperHalfPlane Topology
namespace KroneckerLimit

private theorem cot_value (z : ℍ) :
    -(((π:ℂ)*Complex.cot (π*z)).im) = π+2*π*(Complex.exp (2*π*Complex.I*z) /
      (1-Complex.exp (2*π*Complex.I*z))).re := by
  let q := Complex.exp (2*π*Complex.I*z)
  have hn : 1-q ≠ 0 := sub_ne_zero.mpr (fun he ↦ by
    have := UpperHalfPlane.norm_exp_two_pi_I_lt_one z
    change ‖q‖ < 1 at this
    simp [← he] at this)
  rw [Complex.cot_pi_eq_exp_ratio]
  have he : (q+1)/(Complex.I*(1-q)) = (1+2*(q/(1-q)))*(-Complex.I) := by
    field_simp [hn, Complex.I_ne_zero]
    ring_nf
    rw [Complex.I_sq]; ring
  change -(((π:ℂ)*((q+1)/(Complex.I*(1-q)))).im) = _
  rw [he]
  simp [Complex.mul_im, Complex.mul_re, q]
  ring

theorem endpoint (τ : ℍ) (m : ℕ+) :
    2*τ.im*discrepancy ((m:ℝ)*τ.im) ((m:ℝ)*τ.re) 1 =
      4*π*((Complex.exp (2*π*Complex.I*τ)^(m:ℕ))/
          (1-Complex.exp (2*π*Complex.I*τ)^(m:ℕ)) / m).re := by
  let z : ℍ := ⟨(m:ℂ)*τ, by simpa using mul_pos (show 0 < (m:ℝ) by positivity) τ.im_pos⟩
  have him : z.im = (m:ℝ)*τ.im := by simp [z]
  have hre : z.re = (m:ℝ)*τ.re := by simp [z]
  have he : Complex.exp (2*π*Complex.I*z) = Complex.exp (2*π*Complex.I*τ)^(m:ℕ) := by
    rw [← Complex.exp_nat_mul]; congr 1; change _ * ((m:ℂ)*τ) = _; ring
  have hrow := poisson_row z
  rw [cot_value, he] at hrow
  have hk (n : ℤ) : kernel ((m:ℝ)*τ.im) 1 (n+(m:ℝ)*τ.re) = (‖(z:ℂ)+n‖^2)⁻¹ := by
    rw [← him, ← hre, Complex.sq_norm, Complex.normSq_apply]
    simp [kernel, Real.rpow_neg_one, Complex.add_im, Complex.add_re]; ring_nf
  have hki := kernel_integral (b := z.im) z.im_pos (s := 1) (by norm_num)
  have hi : (∫ t, kernel z.im 1 t) = π/z.im := by
    rw [hki, show (1:ℝ)-1/2=1/2 by norm_num, ← sqrt_eq_rpow, Real.sqrt_div (by norm_num),
      Real.sqrt_sq z.im_pos.le, Gamma_one_half_eq, Gamma_one, div_one, sqrt_one]
    field_simp; nlinarith [sq_sqrt pi_pos.le]
  simp_rw [div_eq_mul_inv] at hrow
  rw [tsum_mul_left] at hrow
  rw [discrepancy, ← him, hi, him]
  simp_rw [hk]
  let Q := Complex.exp (2*π*Complex.I*τ)^(m:ℕ)
  change z.im * _ = π + 2*π*(Q * (1-Q)⁻¹).re at hrow
  change _ = 4*π*((Q/(1-Q)) / ((m:ℝ):ℂ)).re
  rw [Complex.div_ofReal_re]
  rw [him] at hrow
  have hm : (m:ℝ) ≠ 0 := by positivity
  have hy := τ.im_pos.ne'
  rw [div_eq_mul_inv Q]
  field_simp [hm,hy]
  simp only [div_eq_mul_inv, one_mul]
  linear_combination 2*hrow

end KroneckerLimit
end

section
open MeasureTheory Real Filter Set
open scoped Topology UpperHalfPlane
namespace KroneckerLimit

private theorem integral_power {b s : ℝ} (hb : 0 < b) (hs : 1 < s) :
    ∫ t, kernel b s t = √π * (Gamma (s-1/2) / Gamma s) * b^(1-2*s) := by
  rw [kernel_integral hb (by linarith), one_div, Real.inv_rpow (sq_nonneg b),
    ← Real.rpow_natCast_mul hb.le, ← Real.rpow_neg hb.le]
  rw [show -(↑(2:ℕ)*(s-1/2)) = 1-2*s by push_cast; ring]
  ring

private theorem pnat_zeta {u : ℝ} (hu : 1 < u) :
    HasSum (fun m : ℕ+ ↦ (m:ℝ)^(-u)) (riemannZeta (u:ℂ)).re := by
  have h : HasSum (fun n : ℕ ↦ 1/(n:ℂ)^(u:ℂ)) (riemannZeta u) := by
    rw [zeta_eq_tsum_one_div_nat_cpow (by simpa using hu)]
    exact (Complex.summable_one_div_nat_cpow.mpr (by simpa using hu)).hasSum
  have hreal : HasSum (fun n : ℕ ↦ (n:ℝ)^(-u)) (riemannZeta u).re := by
    refine (Complex.hasSum_re h).congr_fun fun n ↦ ?_
    rw [Real.rpow_neg (Nat.cast_nonneg _)]
    have hpow := Complex.ofReal_cpow (Nat.cast_nonneg (α := ℝ) n) u
    change _ = (1 / ((n:ℂ)^(u:ℂ))).re
    push_cast at hpow
    rw [← hpow, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.ofReal_re, one_div]
  have hs := summable_pnat_iff_summable_nat.mpr hreal.summable
  apply hs.hasSum_iff.mpr
  rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ (n:ℝ)^(-u))]
  simpa [Real.zero_rpow (show -u ≠ 0 by linarith), ← hreal.tsum_eq] using hreal.summable.tsum_eq_zero_add.symm

private theorem normalized_integrals (τ : ℍ) {s : ℝ} (hs : 1 < s) :
    HasSum (fun m : ℕ+ ↦ 2*τ.im^s * ∫ t, kernel ((m:ℝ)*τ.im) s t)
      (massFactor τ.im s * (riemannZeta ((2*s-1 : ℝ):ℂ)).re) := by
  refine ((pnat_zeta (u := 2*s-1) (by linarith)).mul_left (massFactor τ.im s)).congr_fun fun m ↦ ?_
  rw [integral_power (mul_pos (by positivity) τ.im_pos) hs, Real.mul_rpow (by positivity) τ.im_pos.le]
  rw [show -(2*s-1) = 1-2*s by ring]
  simp only [massFactor]
  rw [show 1-s = s+(1-2*s) by ring, Real.rpow_add τ.im_pos]
  ring

/-- Exact splitting in the convergence region adjacent to the pole. -/
theorem expansion (τ : ℍ) {s : ℝ} (hs : s ∈ Ioc 1 2) :
    epsteinZeta τ s = (∑' n : ℤ, term τ s (0,n)) +
      2*τ.im^s*(∑' m : ℕ+, rowError τ m s) +
      massFactor τ.im s * (riemannZeta ((2*s-1 : ℝ):ℂ)).re := by
  let row (m : ℤ) := ∑' n : ℤ, term τ s (m,n)
  have even : Function.Even row := by
    intro m
    change ∑' n : ℤ, term τ s (-m,n) = _
    rw [← tsum_comp_neg (f := fun n : ℤ ↦ term τ s (-m,n))]
    apply tsum_congr; intro n
    simp [term, ← neg_add, -neg_add_rev]
  have heq (m : ℕ+) (n : ℤ) : term τ s (m,n) =
      τ.im^s*kernel ((m:ℝ)*τ.im) s (n+(m:ℝ)*τ.re) := by
    have hp : ‖((m:ℂ)*τ+n)‖^2 = ((m:ℝ)*τ.im)^2+((n:ℝ)+(m:ℝ)*τ.re)^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    simp only [term,kernel, Int.cast_natCast, ← hp, ← Real.rpow_natCast_mul (norm_nonneg _)]
    norm_num
  have H := normalized_integrals τ hs.1
  obtain ⟨g,hg,hg'⟩ := uniform_error τ
  have hD := (hg.of_norm_bounded (hg' · s ⟨hs.1.le,hs.2⟩)).hasSum.mul_left (2*τ.im^s)
  have hsum : HasSum (fun m : ℕ+ ↦ 2*row m) _ := (hD.add H).congr_fun fun m ↦ by
    simp only [row, heq, tsum_mul_left, rowError, discrepancy]
    ring
  rw [epstein_rows τ hs.1]
  change ∑' m, row m = _
  rw [tsum_int_eq_zero_add_two_mul_tsum_pnat even (summable_epstein τ hs.1).prod,
    nsmul_eq_mul, Nat.cast_ofNat, ← tsum_mul_left, hsum.tsum_eq]
  change row 0 + _ = row 0 + _ + _
  ring

end KroneckerLimit
end

section
open Filter Real Set
open scoped UpperHalfPlane Topology
namespace KroneckerLimit

private theorem regular_value (τ : ℍ) :
    2*τ.im * (∑' m : ℕ+, rowError τ m 1) =
      -(4*π)*(log ‖ModularForm.eta τ‖ + π*τ.im/12) := by
  let q := Complex.exp (2*π*Complex.I*τ)
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  rw [← tsum_mul_left]
  simp_rw [rowError, endpoint, tsum_mul_left]
  rw [lambert_log hq, log_eta]
  have he : (∑' k : ℕ+, log ‖1-q^(k:ℕ)‖) =
      ∑' n : ℕ, log ‖1-ModularForm.eta_q n τ‖ := by
    rw [tsum_pnat_eq_tsum_succ (f := fun n : ℕ ↦ log ‖1-q^n‖)]
    simp only [ModularForm.eta_q_eq_pow,q]
  rw [he]; ring

/-- Kronecker's first limit formula for the area-normalized Epstein series. -/
theorem kronecker_first_limit (τ : ℍ) :
    Tendsto (fun s : ℝ ↦ epsteinZeta τ s - π/(s-1)) (𝓝[>] 1)
      (𝓝 (2*π*(eulerMascheroniConstant-log 2-log (√τ.im*‖ModularForm.eta τ‖^2)))) := by
  have hdom : Icc (1:ℝ) 2 ∈ 𝓝[>] 1 := by
    filter_upwards [self_mem_nhdsWithin, (gt_mem_nhds (show (1:ℝ)<2 by norm_num)).filter_mono nhdsWithin_le_nhds] with s hs ht
    exact ⟨(mem_Ioi.mp hs).le,ht.le⟩
  have hr := (regular_continuous τ 1 (show (1:ℝ) ∈ Icc 1 2 by norm_num)).tendsto
  have hsub : 𝓝[>] (1:ℝ) ≤ 𝓝[Icc 1 2] 1 := le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hdom)
  have hp : Tendsto (fun s : ℝ ↦ 2*τ.im^s) (𝓝[>] 1) (𝓝 (2*τ.im)) := by
    have hc : Continuous (fun s : ℝ ↦ 2*τ.im^s) := by fun_prop (disch := exact τ.im_pos.ne')
    simpa using (hc.continuousAt (x := 1)).continuousWithinAt (s := Ioi 1) |>.tendsto
  have H := ((zero_row_limit τ).add (hp.mul (hr.mono_left hsub))).add (mass_limit τ.im_pos)
  rw [regular_value] at H
  convert H.congr' _ using 1
  · rw [Real.log_mul (Real.sqrt_pos.mpr τ.im_pos).ne' (pow_ne_zero _ (norm_ne_zero_iff.mpr
      (ModularForm.eta_ne_zero τ.im_pos))), Real.log_sqrt τ.im_pos.le, Real.log_pow]
    ring_nf
  · filter_upwards [self_mem_nhdsWithin,hdom] with s hs hs'
    rw [expansion τ ⟨hs,hs'.2⟩]
    ring

end KroneckerLimit
end

#print axioms KroneckerLimit.lattice_normalization
#print axioms KroneckerLimit.summable_epstein
#print axioms KroneckerLimit.kronecker_first_limit

/- The Euler integral lemma gamma_major adapts code by Robby Sneiderman, copyright 2026,
released under the Apache 2.0 license. See LICENSE-Apache-2.0. -/
import Phase
import GrowthInput
noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory
namespace Fourth
/-- Euler integral, as in PNT+ Backlund/ZeroCountCrude. -/
private theorem gamma_major {z : ℂ} (hz : 0<z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz, Real.Gamma_eq_integral hz]
  unfold Complex.GammaIntegral
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  rw [Set.mem_Ioi] at hx
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
    Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp [Complex.sub_re, Complex.one_re]

private theorem phase_growth : ∃ C : ℝ, 0<C ∧ ∀ s : ℂ, 1/2 ≤ s.re → s.re≤3/2 → 0≤ s.im →
    ‖phase s‖ ≤ C*Real.exp (2*s.im) := by
  obtain ⟨b,hb,bd⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by norm_num : (1/2:ℝ)≤3/2))
    (Real.differentiableOn_Gamma_Ioi.continuousOn.mono (show Icc (1/2:ℝ) (3/2) ⊆ Ioi 0 from fun x h => lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) h.1))
  have bg := Real.Gamma_pos_of_pos (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) hb.1)
  refine ⟨2*Real.Gamma b,by positivity,?_⟩
  intro s hx hx' hy
  have hs : 0<s.re := by linarith
  have mult := Gammaℝ_div_Gammaℝ_one_sub (s := s) (fun n he => by
    have := congrArg Complex.re he; simp at this; linarith [Nat.cast_nonneg (α := ℝ) n])
  have base : (1:ℝ)≤2*Real.pi := by linarith [Real.pi_gt_three]
  have pref : ‖(2*(Real.pi:ℂ))^(-s)‖ ≤ 1 := by
    rw [← ofReal_ofNat (n:=2),← ofReal_mul, norm_cpow_eq_rpow_re_of_pos (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos base (by simp; linarith)
  have gam := (gamma_major hs).trans (bd ⟨hx,hx'⟩)
  have trig : ‖cos (Real.pi*s/2)‖ ≤ Real.exp (2*s.im) := by
    rw [Complex.cos,norm_div,Complex.norm_ofNat]
    apply (div_le_div_of_nonneg_right (norm_add_le _ _) (by norm_num : (0:ℝ)≤2)).trans
    simp only [norm_exp,mul_I_re,neg_im,Complex.div_ofNat_im,mul_im,ofReal_im,ofReal_re,zero_mul,add_zero,neg_neg]
    have hp := Real.pi_lt_four
    have hpi := mul_le_mul_of_nonneg_right hp.le hy
    have hn := mul_nonneg Real.pi_pos.le hy
    have h1 := Real.exp_le_exp.mpr (show -(Real.pi*s.im/2) ≤ 2*s.im by linarith)
    have h2 := Real.exp_le_exp.mpr (show Real.pi*s.im/2 ≤ 2*s.im by linarith)
    linarith
  rw [phase,← div_eq_mul_inv,mult,Gammaℂ_def,norm_mul,norm_mul,norm_mul,Complex.norm_ofNat]
  calc
    _ ≤ 2*1*Real.Gamma b*Real.exp (2*s.im) := by gcongr
    _ = _ := by ring

theorem edge_growth : ∃ B : ℝ, 0<B ∧ ∀ (N : ℕ), 1≤N → ∀ s : ℂ, 1/2 ≤ s.re →
    s.re≤3/2 → 1≤ s.im → ‖(phase s*err N s)^2‖ ≤
    B*Real.exp (12*s.im)*(1+N*budget N) := by
  obtain ⟨C,hC,p⟩ := phase_growth
  refine ⟨2*C^2*(5^8+1),by positivity,?_⟩
  intro N hN s hx hx' hy
  have hy0 : 0≤ s.im := by linarith
  have hns := Complex.norm_le_abs_re_add_abs_im s
  rw [abs_of_nonneg (by linarith : 0≤ s.re),abs_of_nonneg hy0] at hns
  have zne : s≠1 := fun he => by norm_num [he] at hy
  have dist : 1≤‖s-1‖ := by
    exact hy.trans (by simpa using Complex.im_le_norm (s-1))
  have hζ : ‖riemannZeta s‖ ≤ (5*Real.exp s.im)^2 := by
    rw [riemannZeta_eq_inv_sub_mul zne,norm_mul,norm_inv]
    apply (mul_le_of_le_one_left (norm_nonneg _) ((inv_le_one₀ (by linarith : 0<‖s-1‖)).mpr dist)).trans
    apply (ClassicalZFR.growth hx).trans
    apply pow_le_pow_left₀ (by positivity)
    linarith [Real.add_one_le_exp s.im]
  have hζ4 := pow_le_pow_left₀ (norm_nonneg _) hζ 4
  rw [← pow_mul,mul_pow,← Real.exp_nat_mul] at hζ4
  have hPB := P_bound hN hx
  have h0 : 0≤(N:ℝ)*budget N := (sq_nonneg _).trans hPB
  have e8 : 1≤Real.exp (8*s.im) := Real.one_le_exp (by positivity)
  have e4 := Real.exp_pos (4*s.im)
  have et : ‖err N s‖^2 ≤ 2*(5^8+1)*Real.exp (8*s.im)*(1+N*budget N) := by
    have h := norm_sub_le (riemannZeta s^2) (P N s)
    rw [norm_pow] at h
    apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    push_cast at hζ4
    nlinarith [sq_nonneg (‖riemannZeta s‖^2-‖P N s‖),mul_nonneg (sub_nonneg.mpr e8) h0]
  rw [norm_pow,norm_mul,mul_pow]
  calc
    _ ≤ (C*Real.exp (2*s.im))^2*(2*(5^8+1)*Real.exp (8*s.im)*(1+N*budget N)) := by
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (p s hx hx' hy0) _) et (sq_nonneg _) (sq_nonneg _)
    _ = _ := by
      rw [mul_pow,← Real.exp_nat_mul,show 12*s.im = (2:ℕ)*(2*s.im)+8*s.im by push_cast;ring,Real.exp_add]; ring

#print axioms gamma_major
#print axioms phase_growth
end Fourth

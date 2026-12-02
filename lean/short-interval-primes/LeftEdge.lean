import LeftGrowth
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

theorem left_edge_bound : ∃ C : ℝ, 0<C ∧ ∀ x y T U : ℝ,
    2≤T → T≤x → x≤y → 0≤U → U≤2*T →
    ‖VIntegral (fun s => -(weight x y s)*logDeriv riemannZeta s) (-(1/2)) (-U) U‖ ≤
      C*(Real.log x)^2 := by
  obtain ⟨D,hD,H⟩ := left_log_growth
  refine ⟨240*D,by positivity,?_⟩
  intro x y T U ht htx hy hu cap
  have lx := Real.log_le_log (by norm_num : (0:ℝ)<2) (ht.trans htx)
  have l2 := Real.log_two_gt_d9
  have xp : 0<x := by linarith
  have yp : 0<y := by linarith
  let B := D*(1+Real.log (U+2))
  have bpos : 0≤B := by
    have := Real.log_nonneg (by linarith : 1≤U+2); dsimp [B]; positivity
  let s := fun t : ℝ => ((-(1/2):ℝ):ℂ)+(t:ℂ)*I
  have re (t : ℝ) : (s t).re= -(1/2) := by simp [s]
  have im (t : ℝ) : (s t).im=t := by simp [s]
  have point (t : ℝ) (mem : t∈Ioc (-U) U) :
      ‖-(weight x y (s t))*logDeriv riemannZeta (s t)‖ ≤ (6*B)*(1+|t|)⁻¹ := by
    have ha : |t|≤U := abs_le.mpr ⟨mem.1.le,mem.2⟩
    have hb := H (s t) (re t)
    rw [im] at hb
    have hb' : ‖logDeriv riemannZeta (s t)‖≤B := hb.trans (by dsimp [B]; gcongr)
    have r := abs_re_le_norm (s t)
    rw [re,abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)] at r
    have i := abs_im_le_norm (s t)
    rw [im] at i
    have w : ‖weight x y (s t)‖ ≤ 6/(1+|t|) := by
      rw [weight,norm_div]
      apply (div_le_div_iff₀ (by linarith) (by positivity)).mpr
      have p (v : ℝ) (vbig : 1≤v) : ‖(v:ℂ)^(s t)‖≤1 := by
        rw [norm_cpow_eq_rpow_re_of_pos (by linarith),re]
        exact Real.rpow_le_one_of_one_le_of_nonpos vbig (by norm_num)
      have sum := (norm_sub_le ((y:ℂ)^(s t)) ((x:ℂ)^(s t))).trans (add_le_add (p y (by linarith)) (p x (by linarith)))
      nlinarith [mul_le_mul_of_nonneg_right sum (by positivity : 0≤1+|t|)]
    rw [norm_mul,norm_neg]
    exact (mul_le_mul w hb' (norm_nonneg _) (by positivity)).trans_eq (by ring)
  have cont : Continuous (fun t : ℝ => (6*B)*(1+|t|)⁻¹) :=
    continuous_const.mul ((continuous_const.add continuous_abs).inv₀ fun t => by change 1+|t|≠0; positivity)
  rw [VIntegral,norm_smul,norm_I,one_mul]
  apply (intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ point) (cont.intervalIntegrable ..)).trans
  rw [intervalIntegral.integral_const_mul,integral_abs_inv U hu]
  have inc := Real.log_le_log (by linarith : 0<U+2) (show U+2≤x*(2*2) by linarith)
  rw [Real.log_mul xp.ne' (by norm_num),Real.log_mul (by norm_num) (by norm_num)] at inc
  have inc' := Real.log_le_log (by linarith : 0<1+U) (show 1+U≤U+2 by linarith)
  have h₁ : B ≤ D*(5*Real.log x) := by dsimp [B]; apply mul_le_mul_of_nonneg_left _ hD.le; linarith
  have h₂ : 0≤Real.log (1+U) := Real.log_nonneg (by linarith)
  have lp : 0<Real.log x := by linarith
  nlinarith [mul_le_mul h₁ (show Real.log (1+U)≤4*Real.log x by linarith) h₂ (by positivity : 0≤D*(5*Real.log x))]
end ShortPrimes

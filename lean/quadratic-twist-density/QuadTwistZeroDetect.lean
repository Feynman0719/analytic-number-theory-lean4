import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import FoldedTheta
import QuadTwistBridge
import QuadTwistThreeLines
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

open Complex MeasureTheory Set Complex.HadamardThreeLines


namespace QuadTwistZeroDetect
noncomputable section

def gaussianMellin (j : Fin 2) (s : ℂ) : ℂ :=
  Gammaℝ (s + j.val) / 2

theorem mellin_gaussianMonomial (j : Fin 2) {s : ℂ} (hs : 0 < s.re) :
    mellin (fun u ↦ (QuadTwist.gaussianMonomial j u : ℂ)) s = gaussianMellin j s := by
  let f := fun t : ℝ ↦ Complex.exp (-(Real.pi * (t : ℂ)))
  let z : ℂ := s + j.val
  have hz : 0 < (z / 2).re := by
    simp [z]; linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have e : (fun u ↦ (QuadTwist.gaussianMonomial j u : ℂ)) =
      fun u : ℝ ↦ (u : ℂ) ^ (j.val : ℂ) • f (u ^ (2:ℝ)) := by
    ext u
    simp [f,QuadTwist.gaussianMonomial,smul_eq_mul,Complex.ofReal_exp]
  rw [e, mellin_cpow_smul, mellin_comp_rpow]
  change |(2:ℝ)|⁻¹ • (∫ t : ℝ in Ioi 0, (t:ℂ)^(z/2-1) * Complex.exp (-(Real.pi*(t:ℂ)))) =
    Gammaℝ z / 2
  rw [integral_cpow_mul_exp_neg_mul_Ioi hz Real.pi_pos, Gammaℝ_def,
    one_div, inv_cpow _ _ (by rw [arg_ofReal_of_nonneg Real.pi_pos.le]; exact Real.pi_pos.ne),
    ← cpow_neg, ← neg_div]
  norm_num [real_smul]; ring

theorem exists_gaussianMellin_lower (H : ℝ) :
    ∃ m : ℝ, 0 < m ∧ ∀ (j : Fin 2) (s : ℂ), 1/2 ≤ s.re → s.re ≤ 2 →
      |s.im| ≤ H → m ≤ ‖gaussianMellin j s‖ := by
  let K := (Icc (1/2 : ℝ) 2) ×ℂ (Icc (-H) H)
  have hk : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have bound (j : Fin 2) : ∃ b : ℝ, ∀ s ∈ K, ‖(Gammaℝ (s + j.val))⁻¹‖ ≤ b := by
    apply hk.exists_bound_of_continuousOn
    exact (differentiable_Gammaℝ_inv.continuous.comp (continuous_id.add continuous_const)).continuousOn
  choose b hb using bound
  let D := max 1 (max (b 0) (b 1))
  have hd : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  refine ⟨1 / (2*D), by positivity, ?_⟩
  intro j s hs hs' hi
  have hK : s ∈ K := ⟨⟨hs,hs'⟩, abs_le.mp hi⟩
  have hj : b j ≤ D := by
    fin_cases j
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  have hp : 0 < (s + (j.val : ℂ)).re := by simp; linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have hn := norm_pos_iff.mpr (Gammaℝ_ne_zero_of_re_pos hp)
  have h := (hb j s hK).trans hj
  rw [norm_inv, inv_le_iff_one_le_mul₀ hn] at h
  rw [gaussianMellin, norm_div]
  norm_num
  have hh : D⁻¹ ≤ ‖(s + (j.val : ℂ)).Gammaℝ‖ := (inv_le_iff_one_le_mul₀ hd).2 (by linarith)
  linarith

def muCoeff (c : ℕ → ℂ) (n : ℕ) : ℂ := c n * (ArithmeticFunction.moebius n : ℤ)

def thetaTailIntegral (j : Fin 2) (c : ℕ → ℂ) (T : ℝ) : ℝ :=
  ∫ u in Ioi T⁻¹, (‖QuadTwist.thetaSeries j c u‖ + ‖QuadTwist.thetaSeries j (muCoeff c) u‖)/u

def mollifier (j : Fin 2) (c : ℕ → ℂ) (T : ℝ) (s : ℂ) : ℂ :=
  ∫ u in Ioi T⁻¹, (u : ℂ) ^ (s - 1/2 - 1) * QuadTwist.thetaSeries j (muCoeff c) u

theorem norm_muCoeff_le_one {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) (n : ℕ) :
    ‖muCoeff c n‖ ≤ 1 := by
  rw [muCoeff, norm_mul]
  apply (mul_le_mul_of_nonneg_right (hc n) (norm_nonneg _)).trans
  rw [one_mul]
  simpa using (show (|(ArithmeticFunction.moebius n : ℤ)| : ℝ) ≤ 1 by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one)

theorem norm_mollifier_le_thetaTailIntegral (j : Fin 2) {c : ℕ → ℂ}
    (hc : ∀ n, ‖c n‖ ≤ 1) {T : ℝ} (hT : 0 < T) {s : ℂ} (hs : s.re = 1/2) :
    ‖mollifier j c T s‖ ≤ thetaTailIntegral j c T := by
  have ha := inv_pos.mpr hT
  have hi := QuadTwist.integrableOn_norm_thetaSeries_div j hc ha
  have hi' := QuadTwist.integrableOn_norm_thetaSeries_div j (norm_muCoeff_le_one hc) ha
  unfold mollifier thetaTailIntegral
  simp_rw [add_div]
  rw [integral_add hi hi']
  apply (norm_integral_le_integral_norm _).trans
  have eq : (∫ u in Ioi T⁻¹, ‖(u : ℂ) ^ (s - 1/2 - 1) *
      QuadTwist.thetaSeries j (muCoeff c) u‖) =
      ∫ u in Ioi T⁻¹, ‖QuadTwist.thetaSeries j (muCoeff c) u‖ / u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    have hp := ha.trans hu
    dsimp only
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hp]
    have e : (s - 1/2 - 1).re = -1 := by simp [hs]
    rw [e, Real.rpow_neg_one, div_eq_inv_mul]
  rw [eq]
  apply le_add_of_nonneg_left
  exact setIntegral_nonneg measurableSet_Ioi (fun u hu ↦ div_nonneg (norm_nonneg _) (ha.trans hu).le)

theorem norm_omitted_integral_le (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) {s : ℂ} (hs : s.re = 2) :
    ‖∫ u in Ioc 0 T⁻¹, (u : ℂ) ^ (s - 1/2 - 1) * QuadTwist.thetaSeries j c u‖ ≤ 3/T := by
  have h : ∀ u ∈ Ioc (0:ℝ) T⁻¹, ‖(u : ℂ) ^ (s - 1/2 - 1) *
      QuadTwist.thetaSeries j c u‖ ≤ 3 := by
    intro u hu
    have hp := hu.1
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hp,
      show (s - 1/2 - 1).re = 1/2 by simp [hs]; norm_num, ← Real.sqrt_eq_rpow]
    apply (mul_le_mul_of_nonneg_left (norm_theta_le_three_div_sqrt j hc hp)
      (Real.sqrt_nonneg _)).trans_eq
    field_simp [(Real.sqrt_pos.mpr hp).ne']
  apply (norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top) h).trans_eq
  simp [Measure.real, Real.volume_Ioc, (inv_pos.mpr hT).le, div_eq_mul_inv]

private def kernel (n : ℕ+) (j : Fin 2) (s : ℂ) (u : ℝ) : ℂ :=
  (u:ℂ)^(s-1) * (QuadTwist.gaussianMonomial j ((n:ℝ)*u) : ℝ)

private theorem kernel_integral (n : ℕ+) (j : Fin 2) {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi 0, kernel n j s u = (n:ℂ)^(-s) * gaussianMellin j s := by
  simpa [mellin_gaussianMonomial j hs, mellin, kernel, smul_eq_mul] using
    (mellin_comp_mul_left (fun u ↦ (QuadTwist.gaussianMonomial j u : ℂ)) s
      (show (0:ℝ) < n by exact_mod_cast n.pos)).trans
      (by rw [mellin_gaussianMonomial j hs]; simp)

private theorem kernel_norm (n : ℕ+) (j : Fin 2) {s : ℂ} (hs : s.re = 2) {u : ℝ}
    (hu : 0 < u) : ‖kernel n j s u‖ = u * QuadTwist.gaussianMonomial j ((n:ℝ)*u) := by
  rw [kernel, norm_mul, norm_cpow_eq_rpow_re_of_pos hu, sub_re, hs, one_re,
    show (2:ℝ)-1=1 by norm_num, Real.rpow_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by unfold QuadTwist.gaussianMonomial; positivity)]

private theorem kernel_integrable (n : ℕ+) (j : Fin 2) {s : ℂ} (hs : s.re = 2) :
    IntegrableOn (kernel n j s) (Ioi 0) := by
  have hn : (0:ℝ) < n := by exact_mod_cast n.pos
  have cont : ContinuousOn (kernel n j s) (Ioi 0) := by
    apply ContinuousOn.mul
    · intro u hu
      exact (continuousAt_ofReal_cpow_const _ _ (.inr (ne_of_gt hu))).continuousWithinAt
    · unfold QuadTwist.gaussianMonomial; fun_prop
  apply Integrable.mono' ((integrableOn_rpow_mul_exp_neg_mul_sq
    (mul_pos Real.pi_pos (sq_pos_of_pos hn)) (show (-1:ℝ) < 1+j.val by linarith [Nat.cast_nonneg (α := ℝ) j.val])).const_mul
    ((n:ℝ)^j.val)) (cont.aestronglyMeasurable measurableSet_Ioi)
  apply ae_restrict_of_forall_mem measurableSet_Ioi
  intro u hu
  rw [kernel_norm n j hs hu,QuadTwist.gaussianMonomial, Real.rpow_add hu,Real.rpow_one,
    Real.rpow_natCast,mul_pow]
  apply le_of_eq
  ring_nf

theorem full_theta_mellin_right (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    {s : ℂ} (hs : s.re = 2) :
    (∫ u : ℝ in Ioi 0, (u:ℂ)^(s-1/2-1)*QuadTwist.thetaSeries j c u) =
      gaussianMellin j s * LSeries c s := by
  let f := fun (n : ℕ+) (u : ℝ) ↦ c n * kernel n j s u
  have hn (n : ℕ+) : (0:ℝ) < n := by exact_mod_cast n.pos
  have fi (n : ℕ+) : IntegrableOn (f n) (Ioi 0) := (kernel_integrable n j hs).const_mul _
  have fn (n : ℕ+) : (∫ u in Ioi 0, ‖f n u‖) =
      ‖c n‖ * (((n:ℝ)^2)⁻¹ * (gaussianMellin j 2).re) := by
    have a := congrArg Complex.re (kernel_integral n j (s := 2) (by norm_num))
    change RCLike.re (∫ u in Ioi 0, kernel n j 2 u) = _ at a
    rw [← integral_re (kernel_integrable n j (by norm_num : (2:ℂ).re=2))] at a
    simp only [f,norm_mul,integral_const_mul]
    congr 1
    convert a using 1
    · apply setIntegral_congr_fun measurableSet_Ioi
      intro u hu
      dsimp only
      rw [kernel_norm n j hs hu]
      norm_num [kernel]
    · rw [show (n:ℂ)^(-(2:ℂ)) = (((n:ℝ)^2)⁻¹ : ℝ) by push_cast; simp [cpow_neg],re_ofReal_mul]
  have fs : Summable (fun n : ℕ+ ↦ ∫ u in Ioi 0, ‖f n u‖) := by
    have hp : Summable (fun n : ℕ+ ↦ 1/(n:ℝ)^2) := summable_pnat_iff_summable_nat.mpr
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    apply (hp.mul_right |(gaussianMellin j 2).re|).of_nonneg_of_le (fun _ ↦ integral_nonneg (fun _ ↦ norm_nonneg _))
    intro n
    rw [fn,one_div]
    calc
      _ ≤ ‖c n‖ * (((n:ℝ)^2)⁻¹ * |(gaussianMellin j 2).re|) := by gcongr; apply le_abs_self
      _ ≤ 1 * _ := mul_le_mul_of_nonneg_right (hc _) (by positivity)
      _ = _ := one_mul _
  have hsum := hasSum_integral_of_summable_integral_norm fi fs
  have point (u : ℝ) (hu : 0 < u) : (∑' n : ℕ+, f n u) =
      (u:ℂ)^(s-1/2-1) * QuadTwist.thetaSeries j c u := by
    have sq : (↑(Real.sqrt u):ℂ) = (u:ℂ)^((1:ℂ)/2) := by
      rw [Real.sqrt_eq_rpow, ofReal_cpow hu.le]; norm_num
    rw [QuadTwist.thetaSeries, sq, ← mul_assoc, ← cpow_add _ _ (ofReal_ne_zero.mpr hu.ne'),
      show s-1/2-1+1/2 = s-1 by ring, ← tsum_mul_left]
    apply tsum_congr; intro n; dsimp [f,kernel]; ring
  rw [← setIntegral_congr_fun (s := Ioi (0:ℝ)) measurableSet_Ioi (fun u hu ↦ point u hu), ← hsum.tsum_eq]
  simp only [f,integral_const_mul,kernel_integral _ _ (show 0 < s.re by linarith)]
  have hL : Summable (LSeries.term c s) := by
    exact LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ hc n) (by linarith)
  rw [LSeries,hL.tsum_eq_zero_add,LSeries.term_zero,zero_add,
    ← tsum_pnat_eq_tsum_succ (f := LSeries.term c s), ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [LSeries.term_of_ne_zero n.ne_zero,cpow_neg, div_eq_mul_inv]; ring

def detector {q : ℕ} [NeZero q] (j : Fin 2) (χ : DirichletCharacter ℂ q) (T : ℝ) (s : ℂ) : ℂ :=
  gaussianMellin j s * χ.LFunction s * mollifier j (fun n ↦ χ n) T s - gaussianMellin j s ^ 2

theorem differentiable_mollifier (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) : Differentiable ℂ (mollifier j c T) := by
  have eq : mollifier j c T = fun s : ℂ ↦ mellin (cutTheta j (muCoeff c) T⁻¹) (s-1/2) := by
    ext s
    rw [cutMellin_eq j _ (inv_pos.mpr hT)]; rfl
  rw [eq]
  exact (differentiable_cutMellin j (norm_muCoeff_le_one hc) (inv_pos.mpr hT)).comp
    (differentiable_id.sub_const _)

theorem differentiableAt_gaussianMellin (j : Fin 2) {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (gaussianMellin j) s := by
  have hz : Gammaℝ (s+j.val) ≠ 0 := Gammaℝ_ne_zero_of_re_pos (by
    simp; linarith [Nat.cast_nonneg (α := ℝ) j.val])
  have h := ((differentiable_Gammaℝ_inv.comp (differentiable_id.add_const (j.val:ℂ))).differentiableAt
    (x:=s)).inv (inv_ne_zero hz)
  unfold gaussianMellin
  apply DifferentiableAt.div_const
  convert h using 1
  ext z; simp [Function.comp_def]

theorem diffContOnCl_detector {q : ℕ} [NeZero q] (j : Fin 2) {χ : DirichletCharacter ℂ q}
    (hχ : χ ≠ 1) {T : ℝ} (hT : 0 < T) :
    DiffContOnCl ℂ (detector j χ T) (verticalStrip (1/2) 2) := by
  apply DifferentiableOn.diffContOnCl
  intro s hs
  rw [verticalStrip,closure_preimage_re,closure_Ioo (by norm_num : (1/2:ℝ) ≠ 2)] at hs
  have hg := differentiableAt_gaussianMellin j (s:=s) (lt_of_lt_of_le (by norm_num) hs.1)
  exact (((hg.mul (DirichletCharacter.differentiable_LFunction hχ s)).mul
    (differentiable_mollifier j (fun n ↦ χ.norm_le_one n) hT s)).sub (hg.pow 2)).differentiableWithinAt

theorem norm_gaussianMellin_le_real (j : Fin 2) {s : ℂ} (hs : 0 < s.re) :
    ‖gaussianMellin j s‖ ≤ ‖gaussianMellin j s.re‖ := by
  rw [← mellin_gaussianMonomial j hs, ← mellin_gaussianMonomial j (by simpa : 0 < (s.re : ℂ).re)]
  let k := fun u : ℝ ↦ u^(s.re-1) * QuadTwist.gaussianMonomial j u
  have pos (u : ℝ) (hu : 0 < u) : 0 ≤ k u := by
    dsimp [k,QuadTwist.gaussianMonomial]; positivity
  have e : mellin (fun u ↦ (QuadTwist.gaussianMonomial j u : ℂ)) s.re =
      ↑(∫ u in Ioi 0, k u) := by
    rw [← integral_complex_ofReal]; apply setIntegral_congr_fun measurableSet_Ioi
    intro u hu
    dsimp [k]; rw [Complex.ofReal_mul, Complex.ofReal_cpow hu.le]; push_cast; rfl
  rw [e,Complex.norm_real, Real.norm_eq_abs,abs_of_nonneg (setIntegral_nonneg measurableSet_Ioi pos)]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro u hu
  have hp : 0 < u := hu
  dsimp [k]; rw [norm_mul,norm_cpow_eq_rpow_re_of_pos hu,sub_re,one_re,Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by unfold QuadTwist.gaussianMonomial; positivity)]

private theorem norm_gaussianMellin_two_le_one (j : Fin 2) :
    ‖gaussianMellin j 2‖ ≤ 1 := by
  fin_cases j
  · unfold gaussianMellin
    norm_num [Gammaℝ_def, cpow_neg, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    have h := inv_le_one_of_one_le₀ (show 1 ≤ Real.pi by linarith [Real.two_le_pi])
    linarith
  · have e := Gammaℝ_add_two (s := 1) one_ne_zero
    rw [Gammaℝ_one] at e
    unfold gaussianMellin
    norm_num only [Fin.val_one, Nat.cast_one]
    norm_num at e
    rw [e]
    norm_num [norm_div, Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    have h := inv_le_one_of_one_le₀ (show 1 ≤ Real.pi by linarith [Real.two_le_pi])
    field_simp
    nlinarith [Real.two_le_pi]

private theorem norm_LFunction_right {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    {s : ℂ} (hs : s.re = 2) : ‖χ.LFunction s‖ ≤ 3 := by
  rw [χ.LFunction_eq_LSeries (by linarith),LSeries]
  have hb (n : ℕ) : ‖LSeries.term (fun k : ℕ ↦ χ k) s n‖ ≤ 1 / (n:ℝ)^2 := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    rw [LSeries.term_of_ne_zero hn,norm_div,norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
      hs,Real.rpow_two]
    gcongr
    exact χ.norm_le_one _
  have h := hasSum_zeta_two.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hb
  apply (norm_tsum_le_tsum_norm h).trans
  apply (h.tsum_mono hasSum_zeta_two.summable hb).trans
  rw [hasSum_zeta_two.tsum_eq]
  nlinarith [Real.pi_lt_four, Real.pi_pos, sq_nonneg (4-Real.pi),
    mul_nonneg (sub_nonneg.mpr Real.pi_lt_four.le) (add_nonneg Real.pi_pos.le (by norm_num : 0≤(4:ℝ)))]

theorem norm_detector_right {q : ℕ} [NeZero q] (j : Fin 2) (χ : DirichletCharacter ℂ q)
    {T : ℝ} (hT : 0 < T) {s : ℂ} (hs : s.re = 2) : ‖detector j χ T s‖ ≤ 9/T := by
  let c : ℕ → ℂ := fun n ↦ χ n
  have hc (n : ℕ) : ‖c n‖ ≤ 1 := χ.norm_le_one _
  let k := fun u : ℝ ↦ (u:ℂ)^(s-1/2-1)*QuadTwist.thetaSeries j (muCoeff c) u
  have hfull : ∫ u in Ioi 0, k u = gaussianMellin j s * LSeries (muCoeff c) s :=
    full_theta_mellin_right j (norm_muCoeff_le_one hc) hs
  have hprod : χ.LFunction s * LSeries (muCoeff c) s = 1 := by
    rw [χ.LFunction_eq_LSeries (by linarith)]
    exact DirichletCharacter.LSeries.mul_mu_eq_one χ (by linarith)
  have hG : gaussianMellin j s ≠ 0 := by
    apply div_ne_zero _ (by norm_num)
    apply Gammaℝ_ne_zero_of_re_pos; simp; linarith [Nat.cast_nonneg (α := ℝ) j.val]
  have hμ : LSeries (muCoeff c) s ≠ 0 := by intro he; simp [he] at hprod
  have hi : IntegrableOn k (Ioi 0) := by
    by_contra hf
    rw [integral_undef hf] at hfull
    exact (mul_ne_zero hG hμ) hfull.symm
  have split := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi (inv_pos.mpr hT).le))
  rw [Ioc_union_Ioi_eq_Ioi (inv_pos.mpr hT).le,hfull] at split
  have factor : detector j χ T s =
      -(gaussianMellin j s * χ.LFunction s) * ∫ u in Ioc 0 T⁻¹, k u := by
    change gaussianMellin j s * χ.LFunction s * (∫ u in Ioi T⁻¹, k u) - _ = _
    linear_combination (gaussianMellin j s * χ.LFunction s) * (-split) +
      gaussianMellin j s ^ 2 * (hprod)
  rw [factor,norm_mul,norm_neg,norm_mul]
  have hg := norm_gaussianMellin_le_real j (s := s) (by linarith)
  rw [hs] at hg
  calc
    _ ≤ (1*3) * (3/T) := by
      gcongr
      · exact hg.trans (by simpa using norm_gaussianMellin_two_le_one j)
      · exact norm_LFunction_right χ hs
      · exact norm_omitted_integral_le j (norm_muCoeff_le_one hc) hT hs
    _ = _ := by ring

theorem interpolation_at_zero {q : ℕ} [NeZero q] {j : Fin 2} {χ : DirichletCharacter ℂ q}
    {T m C : ℝ} {ρ : ℂ} (hm : 0 ≤ m) (hmρ : m ≤ ‖gaussianMellin j ρ‖)
    (hbox : 1/2 ≤ ρ.re ∧ ρ.re ≤ 2) (hz : χ.LFunction ρ = 0)
    (hd : DiffContOnCl ℂ (detector j χ T) (verticalStrip (1/2) 2))
    (hb : BddAbove ((norm ∘ detector j χ T) '' verticalClosedStrip (1/2) 2))
    (hl : ∀ t : ℝ, ‖detector j χ T ((1/2 : ℂ) + t * I)‖ ≤
      C * (1 + thetaTailIntegral j (fun n ↦ χ n) T)^2)
    (hr : ∀ t : ℝ, ‖detector j χ T (2 + t * I)‖ ≤ 9/T) :
    let w := (ρ.re - 1/2)/(3/2)
    m^2 ≤ (C * (1 + thetaTailIntegral j (fun n ↦ χ n) T)^2)^(1-w) * (9/T)^w := by
  have h := QuadTwistThreeLines.norm_le_of_three_lines_half_two _ hd hb hl hr hbox
  simp only [detector, hz, mul_zero, zero_mul, zero_sub, norm_neg, norm_pow] at h
  exact (pow_le_pow_left₀ hm hmρ 2).trans h

theorem primitive_folded_eq {q : ℕ} [NeZero q] (j : Fin 2) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hn : χ ≠ 1) (hj : χ (-1) = (-1:ℂ)^j.val)
    {a : ℝ} (ha : 0 < a) :
    ∃ ε : ℂ, ‖ε‖ = 1 ∧ ∀ s : ℂ, 0 < s.re →
      gaussianMellin j s * χ.LFunction s = folded j χ a ε (s-1/2) := by
  obtain ⟨ε,hε,H⟩ := theta_reciprocity (fun he ↦ hn (χ.level_one' he)) j hp hj
  refine ⟨ε,hε,?_⟩
  let U := {s : ℂ | 0 < s.re}
  have ho : IsOpen U := isOpen_lt continuous_const continuous_re
  let f := fun s : ℂ ↦ gaussianMellin j s * χ.LFunction s
  let g := fun s : ℂ ↦ folded j χ a ε (s-1/2)
  have hf : AnalyticOnNhd ℂ f U := DifferentiableOn.analyticOnNhd (fun s hs ↦
    ((differentiableAt_gaussianMellin j hs).mul (DirichletCharacter.differentiable_LFunction hn s)).differentiableWithinAt) ho
  have hg : Differentiable ℂ g := (differentiable_folded j χ ha ε).comp (differentiable_id.sub_const _)
  have hr (s : ℂ) (hs : s.re = 2) : f s = g s := by
    dsimp [f,g]
    rw [← mellin_eq_folded j χ ha ε H,χ.LFunction_eq_LSeries (by linarith)]
    exact (full_theta_mellin_right j (fun n ↦ χ.norm_le_one n) hs).symm
  have heq := hf.eqOn_of_preconnected_of_mem_closure (hg.differentiableOn.analyticOnNhd ho)
    (convex_halfSpace_re_gt 0).isPreconnected (z₀:=2) (by norm_num [U]) (by
      rw [Metric.mem_closure_iff]
      intro d hd
      let p : ℂ := 2 + (d/2:ℝ)*I
      refine ⟨p,⟨hr p (by simp [p]),?_⟩,?_⟩
      · change p ≠ 2
        intro he
        have := congrArg Complex.im he
        simp [p] at this; linarith
      · rw [dist_comm,dist_eq_norm]
        simp [p,Complex.norm_real,abs_of_pos hd]; linarith)
  exact fun s hs ↦ heq (show s ∈ U from hs)

private theorem single_tail_le (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    {T : ℝ} (hT : 0 < T) : (∫ u in Ioi T⁻¹, ‖QuadTwist.thetaSeries j c u‖/u) ≤
    thetaTailIntegral j c T := by
  unfold thetaTailIntegral
  simp_rw [add_div]
  rw [integral_add (QuadTwist.integrableOn_norm_thetaSeries_div j hc (inv_pos.mpr hT))
    (QuadTwist.integrableOn_norm_thetaSeries_div j (norm_muCoeff_le_one hc) (inv_pos.mpr hT))]
  apply le_add_of_nonneg_right
  exact setIntegral_nonneg measurableSet_Ioi fun u hu ↦ div_nonneg (norm_nonneg _) ((inv_pos.mpr hT).trans hu).le

theorem norm_completed_left {q : ℕ} [NeZero q] (j : Fin 2) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hn : χ ≠ 1) (hj : χ (-1) = (-1:ℂ)^j.val)
    {T : ℝ} (hT : 0 < T) (hqT : (q:ℝ) ≤ T^2) {s : ℂ} (hs : s.re = 1/2) :
    ‖gaussianMellin j s * χ.LFunction s‖ ≤ 2 * thetaTailIntegral j (fun n ↦ χ n) T := by
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  let a := T⁻¹
  let b := 1/((q:ℝ)*a)
  have ha : 0 < a := inv_pos.mpr hT
  have hb : 0 < b := one_div_pos.mpr (mul_pos hq ha)
  have hab : a ≤ b := by
    dsimp [a,b]
    rw [le_div_iff₀ (mul_pos hq (inv_pos.mpr hT))]
    field_simp
    nlinarith
  let z := s-1/2
  have hz : z.re = 0 := by simp [z,hs]
  obtain ⟨ε,hε,H⟩ := primitive_folded_eq j hp hn hj ha
  rw [H s (by linarith),folded]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_mul,hε,one_mul,norm_natCast_cpow_of_pos (NeZero.pos q),neg_re,
    show (s-1/2).re = 0 from hz,neg_zero,Real.rpow_zero,one_mul,two_mul]
  have tail := single_tail_le j (fun n ↦ χ.norm_le_one n) hT
  apply add_le_add ((norm_cutMellin_zero_re j _ ha hz).trans tail)
  apply (norm_cutMellin_zero_re j _ hb (by simp [hz] : (-z).re=0)).trans
  simp_rw [norm_theta_inverse]
  apply le_trans _ tail
  apply setIntegral_mono_set (QuadTwist.integrableOn_norm_thetaSeries_div j (fun n ↦ χ.norm_le_one n) ha)
    (ae_restrict_of_forall_mem measurableSet_Ioi (fun u hu ↦ div_nonneg (norm_nonneg _) (ha.trans hu).le))
  exact Filter.Eventually.of_forall (fun _ hu ↦ hab.trans_lt hu)

def leftConstant := 2 + max (‖gaussianMellin 0 (1/2)‖^2) (‖gaussianMellin 1 (1/2)‖^2)

theorem norm_detector_left {q : ℕ} [NeZero q] (j : Fin 2) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hn : χ ≠ 1) (hj : χ (-1) = (-1:ℂ)^j.val)
    {T : ℝ} (hT : 0 < T) (hqT : (q:ℝ) ≤ T^2) {s : ℂ} (hs : s.re = 1/2) :
    ‖detector j χ T s‖ ≤ leftConstant * (1+thetaTailIntegral j (fun n ↦ χ n) T)^2 := by
  let J := thetaTailIntegral j (fun n ↦ χ n) T
  let A := max (‖gaussianMellin 0 (1/2)‖^2) (‖gaussianMellin 1 (1/2)‖^2)
  have hA : 0 ≤ A := (sq_nonneg _).trans (le_max_left ..)
  have hJ := norm_mollifier_le_thetaTailIntegral j (fun n ↦ χ.norm_le_one n) hT hs
  change _ ≤ J at hJ
  have hJ₀ := (norm_nonneg _).trans hJ
  have hG := norm_gaussianMellin_le_real j (s:=s) (by linarith)
  rw [hs] at hG
  have hgs : ‖gaussianMellin j s‖^2 ≤ A := by
    apply (pow_le_pow_left₀ (norm_nonneg _) hG 2).trans
    push_cast
    fin_cases j
    · exact le_max_left .. 
    · exact le_max_right ..
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_pow]
  change _ ≤ (2+A)*(1+J)^2
  calc
    _ ≤ 2*J*J + A := add_le_add (mul_le_mul (norm_completed_left j hp hn hj hT hqT hs)
      hJ (norm_nonneg _) (by positivity)) hgs
    _ ≤ _ := by nlinarith [mul_nonneg hA (sq_nonneg J),mul_nonneg hA hJ₀]

theorem bddAbove_detector {q : ℕ} [NeZero q] (j : Fin 2) {χ : DirichletCharacter ℂ q}
    (hp : χ.IsPrimitive) (hn : χ ≠ 1) (hj : χ (-1) = (-1:ℂ)^j.val)
    {T : ℝ} (hT : 0 < T) :
    BddAbove ((norm ∘ detector j χ T) '' verticalClosedStrip (1/2) 2) := by
  let a := T⁻¹
  have ha : 0 < a := inv_pos.mpr hT
  have hq : (0:ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hq' : (1:ℝ) ≤ q := by exact_mod_cast NeZero.one_le (n:=q)
  obtain ⟨ε,hε,H⟩ := primitive_folded_eq j hp hn hj ha
  obtain ⟨A,hA,HA⟩ := norm_cutMellin_le_strip j (fun n ↦ χ.norm_le_one n) ha 0 2
  obtain ⟨B,hB,HB⟩ := norm_cutMellin_le_strip j (fun n ↦ χ⁻¹.norm_le_one n)
    (show 0 < 1/(q*a) by positivity) (-2) 0
  obtain ⟨M,hM,HM⟩ := norm_cutMellin_le_strip j (norm_muCoeff_le_one (fun n ↦ χ.norm_le_one n)) ha 0 2
  have hcont : ContinuousOn (fun r : ℝ ↦ gaussianMellin j r) (Icc (1/2) 2) := by
    intro r hr
    exact ((differentiableAt_gaussianMellin j (s:=r) (by change 0 < r; linarith [hr.1])).continuousAt.comp
      Complex.continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨D,hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨(A+B)*M+D^2,?_⟩
  rintro _ ⟨s,hs,rfl⟩
  change 1/2 ≤ s.re ∧ s.re ≤ 2 at hs
  let z := s-1/2
  have hz : z.re = s.re-1/2 := by simp [z]
  have h₀ : 0 ≤ z.re := by linarith [hs.1]
  have h₂ : z.re ≤ 2 := by linarith [hs.2]
  have hb : ‖gaussianMellin j s * χ.LFunction s‖ ≤ A+B := by
    rw [H s (by linarith [hs.1]),folded]
    apply (norm_add_le ..).trans
    apply add_le_add (HA z h₀ h₂)
    rw [norm_mul,norm_mul,hε,one_mul,norm_natCast_cpow_of_pos (NeZero.pos q)]
    have hpow : (q:ℝ)^(-z).re ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hq' (by simpa using h₀)
    simpa only [one_mul] using mul_le_mul hpow
      (HB (-z) (by simp; linarith) (by simpa using h₀)) (norm_nonneg _) zero_le_one
  have hm : ‖mollifier j (fun n ↦ χ n) T s‖ ≤ M := by
    simpa only [cutMellin_eq j _ ha,mollifier,z,a] using HM z h₀ h₂
  have hg := (norm_gaussianMellin_le_real j (s:=s) (by linarith [hs.1])).trans (hD s.re hs)
  apply (norm_sub_le ..).trans
  rw [norm_mul,norm_pow]
  exact add_le_add (mul_le_mul hb hm (norm_nonneg _) (add_nonneg hA hB)) (pow_le_pow_left₀ (norm_nonneg _) hg 2)

theorem three_lines_bound_of_LFunction_eq_zero (H : ℝ) :
    ∃ m : ℝ, 0 < m ∧ 0 < leftConstant ∧ ∀ {q : ℕ} [NeZero q] (j : Fin 2)
      (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 → χ (-1) = (-1:ℂ)^j.val →
      ∀ {T h : ℝ} {ρ : ℂ}, 1 ≤ T → (q:ℝ) ≤ T^2 → 0 < h →
      1/2+h ≤ ρ.re → ρ.re ≤ 2 → |ρ.im| ≤ H → χ.LFunction ρ = 0 →
      let w := (ρ.re-1/2)/(3/2)
      m^2 ≤ (leftConstant * (1+thetaTailIntegral j (fun n ↦ χ n) T)^2)^(1-w)*(9/T)^w := by
  obtain ⟨m,hm,HL⟩ := exists_gaussianMellin_lower H
  have hA : 0 ≤ max (‖gaussianMellin 0 (1/2)‖^2) (‖gaussianMellin 1 (1/2)‖^2) :=
    (sq_nonneg _).trans (le_max_left ..)
  refine ⟨m,hm,by unfold leftConstant; linarith,?_⟩
  intro q _ j χ hp hn hj T h ρ hT hq hh hρ hr hi hz
  have ht : 0 < T := lt_of_lt_of_le zero_lt_one hT
  have hl : 1/2 ≤ ρ.re := by linarith
  exact interpolation_at_zero hm.le (HL j ρ hl hr hi) ⟨hl,hr⟩ hz
    (diffContOnCl_detector j hn ht) (bddAbove_detector j hp hn hj ht)
    (fun t ↦ norm_detector_left j hp hn hj ht hq (by simp))
    (fun t ↦ norm_detector_right j χ ht (by simp))

/-- Transfer the zero detector to an arbitrary finite family with a supplied tail second moment. -/
theorem card_bad_primitive_family {ι : Type*} (H : ℝ) {h η C₂ : ℝ}
    (hh : 0 < h) (hh' : h < 1/2) (hη : 0 < η) (hC : 0 ≤ C₂) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ᶠ T : ℝ in Filter.atTop, ∀ (B S : Finset ι)
      (q : ι → ℕ) [∀ v, NeZero (q v)] (j : ι → Fin 2) (χ : ∀ v, DirichletCharacter ℂ (q v)),
      B ⊆ S →
      (∀ v ∈ B, (χ v).IsPrimitive ∧ χ v ≠ 1 ∧ (χ v) (-1) = (-1:ℂ)^(j v).val ∧
        (q v:ℝ) ≤ T^2 ∧ ∃ ρ : ℂ, 1/2+h ≤ ρ.re ∧ ρ.re ≤ 2 ∧ |ρ.im| ≤ H ∧ (χ v).LFunction ρ = 0) →
      (∑ v ∈ S, thetaTailIntegral (j v) (fun n ↦ χ v n) T ^ 2) ≤ C₂*T^(2+2*η) →
      (B.card:ℝ) ≤ C₃*T^(2-2*h/(3-2*h)+2*η) := by
  obtain ⟨m,hm,hC₀,detect⟩ := three_lines_bound_of_LFunction_eq_zero H
  obtain ⟨K,hK,hcount⟩ := QuadTwistThreeLines.card_bad_le_of_three_lines_and_l2
    (ι:=ι) hh hh' hη hm hC₀ hC
  refine ⟨K,hK,?_⟩
  filter_upwards [hcount,Filter.eventually_ge_atTop (1:ℝ)] with T hbound hT
  intro B S q _ j χ hBS hz hL
  apply hbound B S (fun v ↦ thetaTailIntegral (j v) (fun n ↦ χ v n) T) hBS _ _ hL
  · intro v _
    exact setIntegral_nonneg measurableSet_Ioi fun u hu ↦
      div_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
        ((inv_pos.mpr (lt_of_lt_of_le zero_lt_one hT)).trans hu).le
  · intro v hv
    obtain ⟨hp,hn,hj,hq,ρ,hl,hr,hi,he⟩ := hz v hv
    exact ⟨ρ.re,⟨hl,hr⟩,detect (j v) (χ v) hp hn hj hT hq hh hl hr hi he⟩

end
end QuadTwistZeroDetect

#print axioms QuadTwistZeroDetect.mellin_gaussianMonomial
#print axioms QuadTwistZeroDetect.exists_gaussianMellin_lower
#print axioms QuadTwistZeroDetect.theta_reciprocity
#print axioms QuadTwistZeroDetect.primitive_folded_eq
#print axioms QuadTwistZeroDetect.differentiable_mollifier
#print axioms QuadTwistZeroDetect.diffContOnCl_detector
#print axioms QuadTwistZeroDetect.bddAbove_detector
#print axioms QuadTwistZeroDetect.norm_completed_left
#print axioms QuadTwistZeroDetect.norm_detector_left
#print axioms QuadTwistZeroDetect.full_theta_mellin_right
#print axioms QuadTwistZeroDetect.norm_omitted_integral_le
#print axioms QuadTwistZeroDetect.norm_detector_right
#print axioms QuadTwistZeroDetect.three_lines_bound_of_LFunction_eq_zero
#print axioms QuadTwistZeroDetect.card_bad_primitive_family

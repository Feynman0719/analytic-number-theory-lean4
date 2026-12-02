import DirichletAverage
import Mathlib.Analysis.Complex.CauchyIntegral

noncomputable section
open Complex MeasureTheory Real Filter Set
open scoped Topology Interval
namespace Newman

private def kernel (ε l : ℝ) (s w : ℂ) :=
  Complex.exp (w^2/ε-w*l)*prefactor (s+w)

theorem analytic_prefactor {w : ℂ} (hw : 0 < w.re) : DifferentiableAt ℂ prefactor w := by
  have hγ := Complex.differentiableAt_Gamma (w/2) (fun m hm => by
    have h : 0 < (w/2).re := by simpa using half_pos hw
    rw [hm] at h
    simp at h
    linarith)
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : DifferentiableAt ℂ (fun z : ℂ => (π:ℂ)^(-z/2)) w :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl hpi)
  have h2 : DifferentiableAt ℂ (fun z : ℂ => Complex.Gamma (z/2)) w :=
    hγ.comp w (show DifferentiableAt ℂ (fun z : ℂ => z/2) w from by fun_prop)
  unfold prefactor Gammaℝ
  fun_prop

private theorem square_shift {ε : ℝ} (he : 0<ε) (l y : ℝ) :
    ((↑(ε*l/2):ℂ)+y*I)^2/ε-((↑(ε*l/2):ℂ)+y*I)*l = (-y^2/ε-ε*l^2/4 : ℝ) := by
  have hn : (ε:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  push_cast
  field_simp
  ring_nf
  simp [I_sq]
  ring

private theorem kernel_left (ε l : ℝ) (s : ℂ) (y : ℝ) :
    kernel ε l s (y*I) = (density ε y : ℂ)*prefactor (s+I*y)*Complex.exp (-I*y*l) := by
  unfold kernel density
  rw [show ((y:ℂ)*I)^2/ε-y*I*l = ((-y^2/ε:ℝ):ℂ) + (-I*y*l) by
    push_cast; rw [mul_pow,I_sq]; ring,Complex.exp_add, ← Complex.ofReal_exp]
  ring

private theorem kernel_right {ε : ℝ} (he : 0<ε) (l : ℝ) (s : ℂ) (y : ℝ) :
    kernel ε l s ((ε*l/2:ℝ)+y*I) =
    (Real.exp (-ε*l^2/4) : ℂ)*((density ε y : ℂ)*prefactor ((s+(ε*l/2:ℝ))+I*y)) := by
  rw [kernel,square_shift he,← Complex.ofReal_exp,sub_eq_add_neg,Real.exp_add]
  unfold density
  push_cast
  rw [show s+(↑ε*↑l/2+↑y*I) = (s+↑ε*↑l/2)+I*y by ring_nf]
  ring_nf

private theorem cap_bound {ε : ℝ} (he : 0 < ε) {s : ℂ} (hs : 0 < s.re) {l : ℝ} (hl : 0 ≤ l) :
    ∃ K : ℝ, ∀ x ∈ Icc 0 (ε*l/2), ∀ y : ℝ,
      ‖kernel ε l s ((x:ℂ)+y*I)‖ ≤ K*(1+y^2)*Real.exp (-y^2/ε) := by
  let d := ε*l/2
  let g (x : ℝ) := (π:ℝ)^(-(s.re+x)/2)*Real.Gamma ((s.re+x)/2)
  have cg : ContinuousOn g (Icc 0 d) := by
    apply continuousOn_of_forall_continuousAt
    intro x hx
    have hp : 0 < (s.re+x)/2 := by linarith [hx.1]
    have hγ := (Real.differentiableAt_Gamma (s := (s.re+x)/2) (fun n hn => by rw [hn] at hp; linarith)).continuousAt
    have hc : ContinuousAt (fun t : ℝ => Real.Gamma ((s.re+t)/2)) x :=
      hγ.comp (f := fun t : ℝ => (s.re+t)/2) (show ContinuousAt (fun t : ℝ => (s.re+t)/2) x by fun_prop)
    unfold g
    fun_prop (disch := positivity)
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn cg
  let A := ‖s‖+d+1
  refine ⟨Real.exp (d^2/ε) * (A^2+1) * |M|,?_⟩
  intro x hx y
  change x ∈ Icc 0 d at hx
  let w : ℂ := x+y*I
  have hr : (s+w).re = s.re+x := by simp [w]
  have hp : 0 < ((s+w)/2).re := by simp [hr]; linarith [hx.1]
  have hg := gamma_vertical_bound hp
  have hgr : ‖Gammaℝ (s+w)‖ ≤ |M| := by
    rw [Gammaℝ_def,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    simp only [Complex.div_ofNat_re,Complex.neg_re,hr] at *
    have hgm : g x ≤ |M| := (le_abs_self _).trans ((hM x hx).trans (le_abs_self _))
    exact (mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg Real.pi_pos.le _)).trans hgm
  have hw : ‖w‖ ≤ d+|y| := by
    apply (norm_add_le _ _).trans
    simp only [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1,norm_mul,norm_I,mul_one]
    linarith [hx.2]
  have hsw := norm_add_le s w
  have hsw' := norm_sub_le (s+w) 1
  rw [norm_one] at hsw'
  have hA : 0 ≤ A := by dsimp [A,d]; positivity
  have hprod : ‖s+w‖*‖s+w-1‖ ≤ 2*(A^2+1)*(1+y^2) := by
    have h1 : ‖s+w‖ ≤ A+|y| := by dsimp [A]; linarith
    have h2 : ‖s+w-1‖ ≤ A+|y| := by dsimp [A]; linarith
    nlinarith [mul_le_mul h1 h2 (norm_nonneg _) (by positivity),
      sq_nonneg (A-|y|),sq_abs y, mul_nonneg (sq_nonneg A) (sq_nonneg y)]
  have hpre : ‖prefactor (s+w)‖ ≤ (A^2+1)*(1+y^2)*|M| := by
    simp only [prefactor,norm_div,norm_mul,Complex.norm_ofNat]
    linarith [mul_le_mul hprod hgr (norm_nonneg _) (by positivity)]
  have hex : ‖Complex.exp (w^2/ε-w*l)‖ ≤ Real.exp (d^2/ε)*Real.exp (-y^2/ε) := by
    rw [Complex.norm_exp,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    simp [w,Complex.div_ofReal_re,pow_two,Complex.mul_re]
    rw [sub_div]
    have hh := div_le_div_of_nonneg_right (mul_self_le_mul_self hx.1 hx.2) he.le
    rw [neg_div]
    linarith only [hh, mul_nonneg hx.1 hl]
  change ‖Complex.exp _ * prefactor (s+w)‖ ≤ _
  rw [norm_mul]
  exact (mul_le_mul hex hpre (norm_nonneg _) (by positivity)).trans_eq (by ring)

private theorem cap_limits {ε : ℝ} (he : 0<ε) {s : ℂ} (hs : 0<s.re) {l : ℝ} (hl : 0≤l) :
    Tendsto (fun y : ℝ => ∫ x in 0..(ε*l/2), kernel ε l s (x+y*I)) atTop (𝓝 0) ∧
    Tendsto (fun y : ℝ => ∫ x in 0..(ε*l/2), kernel ε l s (x+(-y)*I)) atTop (𝓝 0) := by
  let d := ε*l/2
  have hd : 0≤d := by dsimp [d]; positivity
  obtain ⟨K,hK⟩ := cap_bound he hs hl
  have bnd (t : ℝ) : ‖∫ x : ℝ in 0..d, kernel ε l s (x+t*I)‖ ≤
      K*(1+t^2)*Real.exp (-t^2/ε)*|d-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le hd] at hx
    exact hK x ⟨hx.1.le,hx.2⟩ t
  have hq : Tendsto (fun y : ℝ => y^2/ε) atTop atTop :=
    (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const he
  have h0 := Real.tendsto_exp_neg_atTop_nhds_zero.comp hq
  have h1 := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hq
  simp only [Function.comp_def, pow_one] at h0 h1
  have ht : Tendsto (fun t : ℝ => K*(1+t^2)*Real.exp (-t^2/ε)*|d-0|) atTop (𝓝 0) := by
    convert ((h0.add (h1.const_mul ε)).const_mul K).mul_const |d-0| using 1
    · ext t
      simp only [← neg_div]
      field_simp [he.ne']
    · simp
  constructor
  · exact squeeze_zero_norm (fun t => bnd t) ht
  · apply squeeze_zero_norm _ ht
    intro y
    simpa only [neg_sq,Complex.ofReal_neg] using bnd (-y)

theorem gaussian_tilt {ε : ℝ} (he : 0<ε) {s : ℂ} (hs : 0<s.re) {l : ℝ} (hl : 0≤l) :
    (∫ y : ℝ, (density ε y : ℂ)*prefactor (s+I*y)*Complex.exp (-I*y*l)) =
    (Real.exp (-ε*l^2/4) : ℂ)*(∫ y : ℝ, (density ε y : ℂ)*prefactor ((s+(ε*l/2:ℝ))+I*y)) := by
  let d := ε*l/2
  let f := kernel ε l s
  have hd : 0≤d := by unfold d; positivity
  have eps0 : (ε:ℂ) ≠ 0 := by exact_mod_cast he.ne'
  have hlft : Integrable (fun y : ℝ => f (y*I)) := by
    simp only [f,kernel_left]
    apply (prefactor_gaussian_integrable he hs).norm.mono' ?_
    · filter_upwards with y
      simp [Complex.norm_exp]
    · apply AEStronglyMeasurable.mul (prefactor_gaussian_integrable he hs).1
      fun_prop
  have hrt : Integrable (fun y : ℝ => f (d+y*I)) := by
    have hr : 0<(s+(d:ℂ)).re := by simp; linarith
    simpa only [f,d,kernel_right he] using (prefactor_gaussian_integrable he hr).const_mul (Real.exp (-ε*l^2/4) : ℂ)
  have rect (T : ℝ) :
      (∫ x : ℝ in 0..d, f (x+(-T)*I)) - (∫ x : ℝ in 0..d, f (x+T*I)) +
      I*(∫ y : ℝ in -T..T, f (d+y*I)) - I*(∫ y : ℝ in -T..T, f (y*I)) = 0 := by
    have e := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ((-T)*I) (d+T*I) (by
      intro w hw
      have hx := hw.1
      change w.re ∈ uIcc _ _ at hx
      simp [uIcc_of_le hd] at hx
      have hp : 0 < (s+w).re := by rw [Complex.add_re]; linarith [hx.1]
      have hg := (analytic_prefactor hp).comp w (f := fun t : ℂ => s+t) (by fun_prop)
      apply DifferentiableAt.differentiableWithinAt
      unfold f kernel
      fun_prop)
    simpa using e
  obtain ⟨ct,cb⟩ := cap_limits he hs hl
  have h := ((cb.sub ct).add ((intervalIntegral_tendsto_integral hrt tendsto_neg_atTop_atBot tendsto_id).const_mul I)).sub
    ((intervalIntegral_tendsto_integral hlft tendsto_neg_atTop_atBot tendsto_id).const_mul I)
  have eq := tendsto_nhds_unique h (tendsto_const_nhds.congr (fun t => (rect t).symm))
  simp only [sub_self,zero_add, sub_eq_zero, mul_right_inj' I_ne_zero] at eq
  simpa only [f,d,kernel_left,kernel_right he,integral_const_mul] using eq.symm

end Newman

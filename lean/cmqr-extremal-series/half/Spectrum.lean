import Laplace
open Real MeasureTheory Set Filter FourierTransform
noncomputable section
namespace CMQR

def arg (a c t : ℝ) := (c-π*t)/a
def time (a c u : ℝ) := (c-a*u)/π

theorem rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) {a : ℝ} (ha : 0<a) (c : ℝ) :
    (∫ t, g t) = (a/π) • ∫ u, g (time a c u) := by
  have h : ∀ u, time a c u = (-a/π)*u+c/π := by intro u; unfold time; ring
  simp_rw [h]
  rw [Measure.integral_comp_mul_left (fun v => g (v+c/π)) (-a/π),integral_add_right_eq_self,smul_smul]
  have hb : -a/π < 0 := div_neg_of_neg_of_pos (neg_lt_zero.mpr ha) pi_pos
  rw [abs_of_neg (inv_lt_zero.mpr hb),show a/π * -(-a/π)⁻¹ = 1 by field_simp,one_smul]

def powerPoly {N : ℕ} (p : Fin N → ℝ) (u : ℝ) : ℝ :=
  ∑ j, p j * u^(j.val+1) / (j.val+1).factorial

def profile {N : ℕ} (p : Fin N → ℝ) (u : ℝ) : ℝ :=
  if 0 < u then Real.exp (-u)*powerPoly p u else 0

def spectrum {N : ℕ} (a c : ℝ) (p : Fin N → ℝ) (t : ℝ) : ℂ := profile p (arg a c t)

theorem inverseSpectrum {N : ℕ} (p : Fin N → ℝ) {a : ℝ} (ha : 0<a) (c x : ℝ) :
    𝓕⁻ (spectrum a c p) x = (a/π:ℝ) * Complex.exp ((2*c*x:ℝ)*Complex.I) *
      zeta (2*a*x)^2 * polyValue p (zeta (2*a*x)) := by
  let s : ℂ := 1+(2*a*x:ℝ)*Complex.I
  have hs : 0<s.re := by simp [s]
  let ph := Complex.exp ((2*c*x:ℝ)*Complex.I)
  let fp := fun (j : Fin N) u => ((p j:ℂ)/(j.val+1).factorial)*moment (j.val+1) s u
  rw [Real.fourierInv_eq',rescale _ ha c]
  have eq (u : ℝ) :
      Complex.exp (↑(2*π*inner ℝ (time a c u) x)*Complex.I) • spectrum a c p (time a c u) =
       (Ioi (0:ℝ)).indicator (fun y => ph * ∑ j, fp j y) u := by
    have harg : arg a c (time a c u) = u := by unfold arg time; field_simp; ring
    simp only [spectrum, harg,profile]
    by_cases hu : 0<u
    · simp only [hu,ite_true]
      rw [indicator_of_mem hu,smul_eq_mul]
      unfold powerPoly
      push_cast
      rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _
      dsimp [fp,moment,ph]
      have phase : Complex.exp (↑(2*π*inner ℝ (time a c u) x)*Complex.I)*Complex.exp (-↑u) =
          Complex.exp ((2*c*x:ℝ)*Complex.I)*Complex.exp (-s*u) := by
        rw [← Complex.exp_add,← Complex.exp_add]
        congr 1
        simp only [RCLike.inner_apply,conj_trivial,time,s]
        push_cast
        field_simp; ring
      simp only [RCLike.inner_apply,Complex.ofReal_mul,Complex.ofReal_ofNat] at phase ⊢
      linear_combination ((p j:ℂ)*u^(j.val+1)/(j.val+1).factorial)*phase
    · simp [hu]
  simp_rw [eq]; rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_finsetSum]
  · simp only [fp,integral_const_mul,laplaceMoment _ hs]
    simp only [Complex.real_smul,polyValue,Finset.mul_sum]
    apply Finset.sum_congr rfl; intro j _
    change (a/π:ℝ) * (ph * (((p j:ℂ) / (j.val+1).factorial) * ((j.val+1).factorial / s^(j.val+1+1)))) =
      ((a/π:ℝ) * ph * s⁻¹^2) * ((p j:ℂ) * s⁻¹^j.val)
    have hs0 : s ≠ 0 := fun e => by simp [e] at hs
    have hf : ((j.val+1).factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    rw [show j.val+1+1 = j.val+2 by omega,pow_add,inv_pow,inv_pow]
    field_simp
  · intro j _; exact (integrableMoment _ hs).const_mul _
end CMQR

noncomputable section
namespace CMQR
theorem continuousProfile {N : ℕ} (p : Fin N → ℝ) : Continuous (profile p) := by
  have eq : profile p = fun u => if u ≤ 0 then 0 else exp (-u)*powerPoly p u := by
    funext u; by_cases hu : 0<u <;> simp [profile,hu,not_le.mpr,le_of_not_gt]
  rw [eq]
  apply continuous_if_le continuous_id continuous_const continuousOn_const
  · apply Continuous.continuousOn; unfold powerPoly; fun_prop
  · intro x hx; change x=0 at hx; subst x; simp [powerPoly]

theorem forwardSpectrum {N M : ℕ} (h : Fin N → ℝ) (p : Fin M → ℝ)
    {a : ℝ} (ha : 0<a) (c : ℝ) (hn : 0 < ∑ j, h j ^ 2)
    (expand : ∀ z : ℂ, polyValue p z = polyValue h (2*z-1)^2) :
    Admissible (witness a c h) ∧ 𝓕 (witness a c h) = spectrum a c p := by
  have pos : 0 < mass (witness a c h) := by rw [cayleyParseval _ _ ha]; positivity
  have cont : Continuous (witness a c h) := by
    unfold witness polyValue zeta
    have nn (x : ℝ) : 1+(↑(2*a*x):ℂ)*Complex.I ≠ 0 := fun e => by
      have h' := congrArg Complex.re e; simp at h'
    fun_prop (disch := exact nn _)
  have hi : Integrable (witness a c h) := by
    apply (integrable_norm_iff cont.aestronglyMeasurable).mp
    by_contra hn'
    simp [mass, integral_undef hn'] at pos
  have inv : 𝓕⁻ (spectrum a c p) = witness a c h := by
    funext x; rw [inverseSpectrum p ha,expand]; rfl
  have rev (x : ℝ) : 𝓕 (spectrum a c p) x = witness a c h (-x) := by
    simpa only [Real.fourierInv_eq_fourier_neg,neg_neg] using congrFun inv (-x)
  have hs : Integrable (spectrum a c p) := by
    by_contra hn'
    have ez (x : ℝ) : 𝓕 (spectrum a c p) x = 0 :=
      integral_undef (fun hp => hn' ((Real.fourierIntegral_convergent_iff x).mp hp))
    have hzero : witness a c h = 0 := funext fun x => by
      simpa only [neg_neg,Pi.zero_apply] using (rev (-x)).symm.trans (ez (-x))
    simp [hzero,mass] at pos
  have sc : Continuous (spectrum a c p) := Complex.continuous_ofReal.comp ((continuousProfile p).comp
    (show Continuous (arg a c) by unfold arg; fun_prop))
  have ft := sc.fourier_fourierInv_eq hs
    (by simpa only [funext rev] using hi.comp_neg)
  rw [inv] at ft
  exact ⟨⟨hi,pos,fun t => by rw [ft]; exact Complex.ofReal_im _⟩,ft⟩
end CMQR

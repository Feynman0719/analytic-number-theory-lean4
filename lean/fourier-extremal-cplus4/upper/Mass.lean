import Transform
open MeasureTheory Real Set
noncomputable section
namespace SplineGap
theorem phaseAdd (w x j : ℝ) : phase w (x+j) = phase w x * phase w j := by
  simp only [phase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
theorem phaseNorm (w x : ℝ) : ‖phase w x‖ = 1 := by simp [phase,Complex.norm_exp]
theorem momentShift (j w : ℝ) :
    moment (shift j) w = (28:ℂ)⁻¹ * phase (w/28) j * (sinc (w/28/2):ℂ)^14 := by
  let g := fun x : ℝ => phase (w/28) x * (spline 13 (x-j) : ℂ)
  have h : moment (shift j) w = ∫ t, g (28*t) := by
    apply integral_congr_ae
    filter_upwards with t
    simp only [g,shift,phase]
    congr 4
    ring
  rw [h,Measure.integral_comp_mul_left g,← integral_add_right_eq_self g j]
  simp only [g,phaseAdd,add_sub_cancel_right]
  simp_rw [mul_right_comm (phase (w/28) _) (phase (w/28) j)]
  rw [integral_mul_const]
  change |(28:ℝ)⁻¹| • (moment (spline 13) (w/28) * phase (w/28) j) = _
  rw [momentSpline]
  simp [Complex.real_smul,abs_of_pos]
  ring
theorem integrableSincPower : Integrable (fun x : ℝ => sinc x ^ 14) := by
  apply (integrable_inv_one_add_sq.const_mul 2).mono' (by fun_prop)
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_pow]
  have ha := abs_nonneg (sinc x)
  have hb := abs_sinc_le_one x
  have h₁ : |sinc x|^14 ≤ 1 := pow_le_one₀ ha hb
  have h₂ : |sinc x|^14 ≤ |sinc x|^2 :=
    pow_le_pow_of_le_one ha hb (by decide)
  have h₃ : |sinc x|^2*x^2 ≤ 1 := by
    by_cases h : x = 0
    · simp [h]
    rw [sq_abs,sinc_of_ne_zero h,← mul_pow,div_mul_cancel₀ _ h]
    nlinarith [Real.sin_sq_add_cos_sq x,sq_nonneg (cos x)]
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).2
  nlinarith [mul_le_mul_of_nonneg_right h₂ (sq_nonneg x)]
theorem momentIntegrable (g : ℝ → ℝ) (hg : Integrable g) (w : ℝ) :
    Integrable (fun x => phase w x * (g x:ℂ)) := by
  apply hg.norm.mono' ((by unfold phase; fun_prop : Continuous (phase w)).aestronglyMeasurable.mul hg.ofReal.aestronglyMeasurable)
  simp [phaseNorm]
private theorem realMoment (g : ℝ → ℝ) (hg : Integrable g) (y : ℝ) :
    (moment g (2*π*y)).re = ∫ t, g t * cos (2*π*y*t) := by
  change RCLike.re (∫ x, phase (2*π*y) x * (g x:ℂ)) = _
  rw [← integral_re (momentIntegrable g hg (2*π*y))]
  change (∫ x, (phase (2*π*y) x * (g x:ℂ)).re) = _
  apply integral_congr_ae
  filter_upwards with x
  simp only [phase,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,Complex.exp_ofReal_mul_I_re]
  ring
private theorem listInt (l : List (ℤ × ℤ)) : Integrable (fun t => (l.map (fun a => weight a t)).sum) := by
  induction l with
  | nil => simp
  | cons a l ih => exact (weightIntegrable a).add ih
private theorem momentList (l : List (ℤ × ℤ)) (w : ℝ) :
    moment (fun t => (l.map (fun a => weight a t)).sum) w =
      (l.map (fun a => (a.2:ℂ)/10^15 * moment (shift a.1) w)).sum := by
  induction l with
  | nil => simp [moment]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    unfold moment at *
    simp_rw [Complex.ofReal_add,mul_add]
    rw [integral_add (momentIntegrable _ (weightIntegrable a) _) (momentIntegrable _ (listInt l) _),ih]
    congr 1
    simp only [weight,Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_ofNat,Complex.ofReal_intCast]
    simp_rw [mul_left_comm (phase w _) ((a.2:ℂ)/10^15)]
    rw [integral_const_mul]

def wave (a : ℤ × ℤ) (y : ℝ) : ℂ :=
  (a.2:ℂ)/10^15 * ((28:ℂ)⁻¹ * phase (2*π*y/28) a.1 * (sinc (2*π*y/28/2):ℂ)^14)
theorem F_expansion (y : ℝ) : F y = ((terms.map (fun a => wave a y)).sum).re := by
  rw [F,← realMoment W W_integrable]
  have h := momentList terms (2*π*y)
  change moment W (2*π*y) = _ at h
  rw [h]
  simp only [momentShift,wave]
private theorem waveInt (a : ℤ × ℤ) : Integrable (wave a) := by
  have h := integrableSincPower.comp_mul_left' (by positivity : π/28 ≠ 0)
  have ht : Integrable (fun y : ℝ => (sinc (2*π*y/28/2):ℂ)^14) := by
    convert h.ofReal (𝕜 := ℂ) using 1
    ext y
    push_cast
    ring_nf
    rfl
  have hphase : Continuous (fun y : ℝ => phase (2*π*y/28) a.1) := by unfold phase; fun_prop
  have hprod := ht.bdd_mul (c := 1) hphase.aestronglyMeasurable
    (Filter.Eventually.of_forall (fun y => (phaseNorm (2*π*y/28) a.1).le))
  convert (hprod.const_mul (28:ℂ)⁻¹).const_mul ((a.2:ℂ)/10^15) using 1
  ext y
  simp only [wave,mul_assoc]
theorem F_integrable : Integrable F := by
  have h (l : List (ℤ × ℤ)) : Integrable (fun y => (l.map (fun a => wave a y)).sum) := by
    induction l with
    | nil => simp
    | cons a l ih => exact (waveInt a).add ih
  rw [show F = _ from funext F_expansion]
  exact (h terms).re
theorem F_continuous : Continuous F := by
  have h (l : List (ℤ × ℤ)) : Continuous (fun y => (l.map (fun a => wave a y)).sum) := by
    induction l with
    | nil => exact continuous_const
    | cons a l ih =>
      apply Continuous.add _ ih
      unfold wave phase
      fun_prop
  rw [show F = _ from funext F_expansion]
  exact Complex.continuous_re.comp (h terms)
theorem massPositive : 0 < M := by
  apply (integral_pos_iff_support_of_nonneg (fun x => abs_nonneg (F x)) F_integrable.abs).2
  apply (F_continuous.abs.isOpen_support).measure_pos volume
  exact ⟨0,by simp [Function.mem_support,F_at_zero,fZero]⟩
end SplineGap

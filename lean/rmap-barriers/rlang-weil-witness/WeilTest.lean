import Criteria
import Mathlib.Analysis.Convolution

noncomputable section
open MeasureTheory
open scoped ContDiff ComplexConjugate

namespace RLang

/-- Additive autocorrelation of a real test in logarithmic coordinates. -/
def autocorrelation (f : ℝ → ℝ) (t : ℝ) : ℝ := ∫ u, f u * f (-(t-u))

private lemma weighted_integrable {f : ℝ → ℝ} (hf : Continuous f)
    (hc : HasCompactSupport f) (w : ℂ) :
    Integrable (fun t : ℝ ↦ (f t : ℂ) * Complex.exp (w*t)) := by
  have hs : HasCompactSupport (fun t ↦ (f t : ℂ)) := hc.comp_left Complex.ofReal_zero
  exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hs.mul_right

/-- On compactly supported real tests, the reflected product is the transform
of the actual autocorrelation. The identity holds at every complex frequency. -/
theorem G_autocorrelation {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (s : ℂ) : G (autocorrelation f) s = G f s * conj (G f (1-conj s)) := by
  let w := s - 1/2
  let a (t : ℝ) : ℂ := f t * Complex.exp (w*t)
  let b (t : ℝ) : ℂ := f (-t) * Complex.exp (w*t)
  have ha : Integrable a := weighted_integrable hf hc w
  have hb : Integrable b := weighted_integrable (hf.comp continuous_neg)
    (hc.comp_homeomorph (Homeomorph.neg ℝ)) w
  have conv := integral_convolution (ContinuousLinearMap.mul ℂ ℂ) ha hb
  have flipped : (∫ x, b x) = conj (G f (1-conj s)) := by
    rw [← integral_neg_eq_self b, G, ← integral_conj]
    apply integral_congr_ae
    filter_upwards with x
    simp only [b, neg_neg, Complex.ofReal_neg, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
      map_sub, map_one, map_div₀, map_ofNat, RingHomCompTriple.comp_apply]
    congr 2
    dsimp [w]
    ring
  rw [← flipped]
  change _ = (∫ x, a x) * (∫ x, b x)
  rw [← show (∫ x, convolution a b (ContinuousLinearMap.mul ℂ ℂ) volume x) =
      (∫ x, a x) * (∫ x, b x) from conv]
  unfold G
  apply integral_congr_ae
  filter_upwards with t
  unfold autocorrelation convolution
  rw [← integral_complex_ofReal, ← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with u
  change _ = a u * b (t-u)
  simp only [a, b, Complex.ofReal_mul, Complex.ofReal_sub]
  rw [show w*(t:ℂ) = w*(u:ℂ) + w*((t:ℂ)-u) by ring, Complex.exp_add]
  ring

/-- Real bilateral Laplace transform at the centered frequency w = s - 1/2. -/
def moment (f : ℝ → ℝ) (w : ℝ) : ℝ := ∫ u : ℝ, f u * Real.exp (w * u)

lemma G_real (f : ℝ → ℝ) (s : ℝ) : G f s = (moment f (s-1/2) : ℂ) := by
  unfold G moment
  rw [← integral_complex_ofReal (μ := volume) (f := fun u : ℝ ↦ f u * Real.exp ((s-1/2)*u))]
  simp only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_sub,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]

private lemma integrable_weight (f : ℝ → ℝ) (hf : Continuous f)
    (hc : HasCompactSupport f) (w : ℝ) :
    Integrable (fun u ↦ f u * Real.exp (w*u)) :=
  (hf.mul (by fun_prop)).integrable_of_hasCompactSupport hc.mul_right

/-- Integration by parts; compact support removes both boundary terms. -/
lemma moment_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f)
    (w : ℝ) : moment (deriv f) w = -w * moment f w := by
  let e := fun u : ℝ ↦ Real.exp (w*u)
  have he (u : ℝ) : HasDerivAt e (w * e u) u := by
    simpa [e, mul_comm] using (((hasDerivAt_id u).const_mul w).exp)
  have df := (contDiff_infty_iff_deriv.mp hf).2
  have parts := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := f) (v := e) (u' := deriv f) (v' := fun x ↦ w * e x)
    (fun x _ ↦ ((contDiff_infty_iff_deriv.mp hf).1 x).hasDerivAt)
    (fun x _ ↦ he x)
    ((hf.continuous.mul (by dsimp [e]; fun_prop)).integrable_of_hasCompactSupport hc.mul_right)
    (integrable_weight _ df.continuous hc.deriv w)
    (integrable_weight _ hf.continuous hc w)
  have pull (x : ℝ) : f x * (w * e x) = w * (f x * e x) := by ring
  simp only [pull, integral_const_mul] at parts
  change w * moment f w = -moment (deriv f) w at parts
  linarith only [parts, neg_mul w (moment f w)]

def bump : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

lemma bump_mass_pos : 0 < moment bump (1/4) := by
  apply Continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
    ((bump.contDiff (n := 0)).continuous.mul (by fun_prop)) bump.hasCompactSupport.mul_right
  · exact fun u ↦ mul_nonneg bump.nonneg (Real.exp_pos _).le
  · have hb : bump 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
    simp [hb]

def h (u : ℝ) : ℝ := (moment bump (1/4))⁻¹ * bump u

lemma h_smooth : ContDiff ℝ ∞ h := contDiff_const.mul bump.contDiff
lemma h_compact : HasCompactSupport h := bump.hasCompactSupport.mul_left

lemma h_normalized : moment h (1/4) = 1 ∧ moment h (-1/4) = 1 := by
  have pos : moment h (1/4) = 1 := by
    unfold h moment
    simp_rw [mul_assoc, integral_const_mul]
    exact inv_mul_cancel₀ bump_mass_pos.ne'
  refine ⟨pos, ?_⟩
  refine Eq.trans ?_ pos
  unfold moment
  conv_rhs => rw [← integral_neg_eq_self]
  simp [h, bump.neg, neg_div, neg_mul]

/-- The third derivative imposes both pole cancellations and separates the reflected pair. -/
def g (u : ℝ) : ℝ := (1/4) * deriv h u - deriv (deriv (deriv h)) u

private lemma derivative_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2

lemma g_smooth : ContDiff ℝ ∞ g :=
  (contDiff_const.mul (derivative_smooth h_smooth)).sub
    (derivative_smooth (derivative_smooth (derivative_smooth h_smooth)))

lemma g_compact : HasCompactSupport g :=
  (HasCompactSupport.mul_left h_compact.deriv).sub h_compact.deriv.deriv.deriv

theorem moment_g (w : ℝ) : moment g w = (w^3 - w/4) * moment h w := by
  have d1 := derivative_smooth h_smooth
  have d2 := derivative_smooth d1
  have d3 := derivative_smooth d2
  have eqn : moment g w = (1/4) * moment (deriv h) w -
      moment (deriv (deriv (deriv h))) w := by
    unfold g moment
    simp_rw [sub_mul, mul_assoc]
    rw [integral_sub, integral_const_mul]
    · exact (integrable_weight _ d1.continuous h_compact.deriv w).const_mul _
    · exact integrable_weight _ d3.continuous h_compact.deriv.deriv.deriv w
  rw [eqn, moment_deriv d2 h_compact.deriv.deriv, moment_deriv d1 h_compact.deriv,
    moment_deriv h_smooth h_compact]
  ring

theorem test_values : G g 0 = 0 ∧ G g 1 = 0 ∧ G g (3/4) = -3/64 ∧ G g (1/4) = 3/64 := by
  have eval (s : ℝ) := (G_real g s).trans (congrArg Complex.ofReal (moment_g (s-1/2)))
  refine ⟨?_, ?_, ?_, ?_⟩
  · convert eval 0 using 1
    norm_num
  · convert eval 1 using 1
    norm_num
  · convert eval (3/4) using 1 <;> norm_num [h_normalized.1]
  · have hm : moment h (-(1/4)) = 1 := by rw [← neg_div]; exact h_normalized.2
    convert eval (1/4) using 1 <;> norm_num [hm]

theorem admissible_g : Admissible g := ⟨g_smooth, g_compact, test_values.1, test_values.2.1⟩
end RLang

import MR3Poisson

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex
namespace MR2016

/-- Generalized Dirichlet series, with the absolute coefficient weight absorbed in b. -/
def boundarySeries (b : ℕ → ℂ) (freq : ℕ → ℝ) (y : ℝ) :=
  ∑' n, b n * Complex.exp ((-(y*freq n):ℝ)*I)

def dampedSeries (b : ℕ → ℂ) (freq : ℕ → ℝ) (a y : ℝ) :=
  ∑' n, b n * Complex.exp ((-(y*freq n):ℝ)*I) * (Real.exp (-(a*freq n)):ℝ)

private lemma weight_nonneg (v : ℝ) : 0≤cauchyWeight v := by unfold cauchyWeight; positivity

private lemma oscillation (u : ℝ) : ‖Complex.exp ((u:ℂ)*I)‖=1 := by simp [Complex.norm_exp]

lemma boundarySeries_norm (b : ℕ → ℂ) (freq : ℕ → ℝ) (hb : Summable fun n => ‖b n‖) (y : ℝ) :
    ‖boundarySeries b freq y‖ ≤ ∑' n, ‖b n‖ := by
  apply tsum_of_norm_bounded hb.hasSum
  intro n
  rw [norm_mul,oscillation,mul_one]

private lemma series_continuous (b : ℕ → ℂ) (freq : ℕ → ℝ) (hb : Summable fun n => ‖b n‖) :
    Continuous (boundarySeries b freq) := by
  apply continuous_tsum (fun n => by fun_prop) hb
  intro n y
  rw [norm_mul,oscillation,mul_one]

theorem poisson_damping (b : ℕ → ℂ) (freq : ℕ → ℝ) (hb : Summable fun n => ‖b n‖)
    (hfreq : ∀ n, 0≤freq n) (a y : ℝ) (ha : 0≤a) :
    dampedSeries b freq a y = ∫ v : ℝ, boundarySeries b freq (y-a*v)*(cauchyWeight v:ℂ) := by
  let F := fun (n : ℕ) (v : ℝ) => b n*Complex.exp ((-((y-a*v)*freq n):ℝ)*I)*(cauchyWeight v:ℂ)
  have normF (n : ℕ) (v : ℝ) : ‖F n v‖=‖b n‖*cauchyWeight v := by
    simp only [F,norm_mul,oscillation,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (weight_nonneg v)]
  have hi (n : ℕ) : Integrable (F n) := by
    refine (cauchyWeight_integrable.const_mul ‖b n‖).mono' (by dsimp [F,cauchyWeight]; fun_prop) ?_
    exact .of_forall fun v => (normF n v).le
  have bnd : Summable fun n => ∫ v, ‖F n v‖ := by
    simpa only [normF,integral_const_mul,cauchyWeight_mass,mul_one] using hb
  have id (n : ℕ) : (∫ v, F n v) =
      b n*Complex.exp ((-(y*freq n):ℝ)*I)*(Real.exp (-(a*freq n)):ℝ) := by
    have split (v : ℝ) : F n v = (b n*Complex.exp ((-(y*freq n):ℝ)*I)) *
        (Complex.exp (((a*freq n)*v:ℝ)*I)*(cauchyWeight v:ℂ)) := by
      unfold F
      rw [show (↑(-((y-a*v)*freq n)):ℂ)*I=(↑(-(y*freq n)):ℂ)*I+(↑((a*freq n)*v):ℂ)*I by push_cast; ring,Complex.exp_add]; ring
    simp_rw [split]
    rw [integral_const_mul,cauchy_character,abs_of_nonneg (mul_nonneg ha (hfreq n))]
  unfold dampedSeries
  simp_rw [←id]
  rw [integral_tsum_of_summable_integral_norm hi bnd]
  apply integral_congr_ae
  filter_upwards with v
  exact tsum_mul_right

private lemma cauchy_tail {R : ℝ} (hR : 0<R) :
    (∫ v in (Ioc (-R) R)ᶜ, cauchyWeight v) ≤ 2/(Real.pi*R) := by
  have area : (∫ v in Ioc (-R) R, cauchyWeight v)=(Real.arctan R-Real.arctan (-R))/Real.pi := by
    rw [←intervalIntegral.integral_of_le (by linarith : -R≤R)]
    unfold cauchyWeight
    rw [intervalIntegral.integral_div,integral_inv_one_add_sq]
  have total := integral_add_compl measurableSet_Ioc (s := Ioc (-R) R) cauchyWeight_integrable
  rw [area,cauchyWeight_mass,Real.arctan_neg] at total
  have bound := Real.arctan_le_self (inv_pos.mpr hR).le
  rw [Real.arctan_inv_of_pos hR] at bound
  rw [show 2/(Real.pi*R)=(2*R⁻¹)/Real.pi by ring,le_div_iff₀ Real.pi_pos]
  field_simp at total
  linarith

/-- The horizontal majorization of GS (2.5); the frequency loss and absolute error are explicit. -/
theorem horizontal_centered (b : ℕ → ℂ) (freq : ℕ → ℝ) (hb : Summable fun n => ‖b n‖)
    (hfreq : ∀ n, 0≤freq n) (a y T c : ℝ) (ha : 0<a) (hT : 0<T) (hy : |y-c|≤T) :
    ∃ v : ℝ, |v-c|≤2*T ∧ ‖dampedSeries b freq a y‖ ≤ ‖boundarySeries b freq v‖ +
      (2*a/(Real.pi*T))*(∑' n, ‖b n‖) := by
  let S := boundarySeries b freq
  let R := T/a
  let I' := Ioc (-R) R
  have rp : 0<R := div_pos hT ha
  obtain ⟨v,hv,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (show c-2*T≤c+2*T by linarith))
    (series_continuous b freq hb).norm.continuousOn
  refine ⟨v,abs_le.mpr ⟨by linarith [hv.1],by linarith [hv.2]⟩,?_⟩
  let g := fun w : ℝ => S (y-a*w)*(cauchyWeight w:ℂ)
  let B := ∑' n, ‖b n‖
  have bd (w : ℝ) : ‖g w‖ ≤ B*cauchyWeight w := by
    rw [show ‖g w‖=‖S (y-a*w)‖*cauchyWeight w by simp [g,abs_of_nonneg (weight_nonneg w)]]
    exact mul_le_mul_of_nonneg_right (boundarySeries_norm b freq hb _) (weight_nonneg w)
  have sw : Continuous S := series_continuous b freq hb
  have gi : Integrable g := (cauchyWeight_integrable.const_mul B).mono' (by dsimp [g,cauchyWeight]; fun_prop) (.of_forall bd)
  have near : ‖∫ w in I', g w‖ ≤ ‖S v‖ := by
    apply le_trans (norm_integral_le_of_norm_le (g := fun w => ‖S v‖*cauchyWeight w)
      (cauchyWeight_integrable.const_mul _).integrableOn ?_)
    · rw [integral_const_mul]; apply mul_le_of_le_one_right (norm_nonneg _)
      rw [←cauchyWeight_mass]; exact setIntegral_le_integral cauchyWeight_integrable (.of_forall weight_nonneg)
    · filter_upwards [ae_restrict_mem (show MeasurableSet I' from measurableSet_Ioc)] with w hw
      rw [show ‖g w‖=‖S (y-a*w)‖*cauchyWeight w by simp [g,abs_of_nonneg (weight_nonneg w)]]
      apply mul_le_mul_of_nonneg_right _ (weight_nonneg w)
      apply hm
      have t1 := mul_le_mul_of_nonneg_left hw.2 ha.le
      have t2 := mul_le_mul_of_nonneg_left hw.1.le ha.le
      have eq : a*R=T := by dsimp [R]; field_simp
      constructor <;> nlinarith [(abs_le.mp hy).1,(abs_le.mp hy).2]
  have far : ‖∫ w in I'ᶜ, g w‖ ≤ B*(2/(Real.pi*R)) := by
    apply (norm_integral_le_of_norm_le (cauchyWeight_integrable.const_mul B).integrableOn (.of_forall bd)).trans
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (cauchy_tail rp) (tsum_nonneg fun _ => norm_nonneg _)
  rw [poisson_damping b freq hb hfreq a y ha.le]
  change ‖∫ w, g w‖≤_
  rw [← integral_add_compl (s := I') measurableSet_Ioc gi]
  apply (norm_add_le ..).trans
  apply (add_le_add near far).trans_eq
  dsimp [R,B,S]; field_simp
theorem horizontal_bound (b : ℕ → ℂ) (freq : ℕ → ℝ) (hb : Summable fun n => ‖b n‖)
    (hfreq : ∀ n, 0≤freq n) (a y T : ℝ) (ha : 0<a) (hT : 0<T) (hy : |y|≤T) :
    ∃ v : ℝ, |v|≤2*T ∧ ‖dampedSeries b freq a y‖ ≤ ‖boundarySeries b freq v‖ +
      (2*a/(Real.pi*T))*(∑' n, ‖b n‖) := by
  simpa only [sub_zero] using horizontal_centered b freq hb hfreq a y T 0 ha hT (by simpa only [sub_zero] using hy)

end MR2016

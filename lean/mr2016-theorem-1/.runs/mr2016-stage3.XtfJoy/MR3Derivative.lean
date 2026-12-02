import MR3LogTail

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Complex
namespace MR2016

def shiftedCoeff (X : ℝ) (f : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℂ :=
  smoothCoeff X f n * (Real.exp (-(a*Real.log n)):ℝ)

def logCoeff (X : ℝ) (f : ℕ → ℝ) (a : ℝ) (n : ℕ) : ℂ :=
  shiftedCoeff X f a n * (Real.log n:ℝ)

lemma shifted_major {X a : ℝ} {f : ℕ → ℝ} (hf : ∀ n, |f n|≤1) {n : ℕ} (hn : 0<n) :
    ‖shiftedCoeff X f a n‖≤(n:ℝ)^(-1-a) := by
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  by_cases h : n∈Nat.factoredNumbers (primesAt X)
  · rw [shiftedCoeff,smoothCoeff,indicator_of_mem h,norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,
      Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hf n) np.le) (Real.exp_pos _).le).trans_eq
    rw [Real.rpow_sub np,Real.rpow_neg_one,Real.rpow_def_of_pos np,Real.exp_neg]
    simp [div_eq_mul_inv,mul_comm]
  · simp [shiftedCoeff,smoothCoeff,h,Real.rpow_nonneg np.le]

lemma logCoeff_bounds (X : ℝ) (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) {a T : ℝ} (ha : 0<a) (hu : a≤1) (ht : 0<T) :
    Summable (fun n => ‖logCoeff X f a n‖) ∧ Summable (fun n : ℕ => (T+n)*‖logCoeff X f a n‖^2) ∧
    (∑' n : ℕ, (T+n)*‖logCoeff X f a n‖^2) ≤ 192*T+8/a^3 := by
  apply derivative_coefficients ha hu ht (by simp [logCoeff])
  intro n hn
  have hl := Real.log_nonneg (show (1:ℝ)≤n by exact_mod_cast hn)
  rw [logCoeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,mul_comm]
  exact mul_le_mul_of_nonneg_left (shifted_major hf hn) hl

lemma damped_eq (X : ℝ) (f : ℕ → ℝ) (a y : ℝ) :
    dampedSeries (smoothCoeff X f) (fun n => Real.log n) a y =
      boundarySeries (shiftedCoeff X f a) (fun n => Real.log n) y := by
  apply tsum_congr; intro n; unfold shiftedCoeff; ring

private lemma wave_deriv (b : ℂ) (u y : ℝ) :
    HasDerivAt (fun v : ℝ => b*Complex.exp ((-(v*u):ℝ)*I))
      (b*Complex.exp ((-(y*u):ℝ)*I)*((-u:ℝ)*I)) y := by
  have lin := (((hasDerivAt_id y).mul_const u).neg.ofReal_comp).mul_const I
  have e := (lin.cexp).const_mul b
  convert e using 1 <;> simp; ring

/-- The ordinary derivative along the height parameter is precisely the log-weighted smooth series. -/
theorem damped_height_derivative (X : ℝ) (f : ℕ → ℝ) (hm : RealMultiplicative f) (hf : ∀ n, |f n|≤1)
    (a y : ℝ) (ha : 0<a) (hu : a≤1) :
    HasDerivAt (fun v => dampedSeries (smoothCoeff X f) (fun n => Real.log n) a v)
      (-I*boundarySeries (logCoeff X f a) (fun n => Real.log n) y) y := by
  let b := shiftedCoeff X f a
  let g := fun (n : ℕ) (v : ℝ) => b n*Complex.exp ((-(v*Real.log n):ℝ)*I)
  let d := fun (n : ℕ) (v : ℝ) => g n v*((-Real.log n:ℝ)*I)
  have lg := (logCoeff_bounds X f hf ha hu (show (0:ℝ)<1 by norm_num)).1
  have sn := (smooth_boundary X f hm hf 0).1
  have nlog (n : ℕ) : 0≤Real.log n := by cases n with
    | zero => simp
    | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos n
  have sb : Summable fun n => ‖b n‖ := sn.of_nonneg_of_le (fun n => norm_nonneg _) fun n => by
    rw [show ‖b n‖=‖smoothCoeff X f n‖*Real.exp (-(a*Real.log n)) by simp only [b,shiftedCoeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ha.le (nlog n))))
  have der := hasDerivAt_tsum (g := g) (g' := d) (y₀ := 0) lg (fun n v => wave_deriv (b n) (Real.log n) v)
    (fun n v => by
      change ‖d n v‖ ≤ ‖b n*(Real.log n:ℝ)‖
      simp only [d,g,norm_mul,norm_I,mul_one,show ∀ u : ℝ, ‖Complex.exp ((u:ℂ)*I)‖=1 by intro; simp [Complex.norm_exp],
        Complex.norm_real,Real.norm_eq_abs,abs_neg,le_refl])
    (by simpa [g] using sb.of_norm) y
  simp_rw [damped_eq]
  change HasDerivAt (fun v => ∑' n, g n v) _ _
  convert der using 1
  rw [boundarySeries,←tsum_mul_left]
  exact tsum_congr fun n => by dsimp [d,g,b,logCoeff]; push_cast; ring

/-- GS (3.11), on the actual derivative coefficients of the Euler product. -/
theorem log_derivative_high_tail : ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, ∀ f : ℕ → ℝ, (∀ n, |f n|≤1) →
    ∀ a T : ℝ, 0<a → a≤1 → 0<T →
      (∫ v in {v : ℝ | T < |v|}, ‖boundarySeries (logCoeff X f a) (fun n => Real.log n) v‖^2*cauchyWeight v)
      ≤ C*(1/T+1/(a^3*T^2)) := by
  obtain ⟨C,hC,H⟩ := dirichlet_high_tail
  refine ⟨192*C,by positivity,?_⟩
  intro X f hf a T ha hu ht
  obtain ⟨s,sw,est⟩ := logCoeff_bounds X f hf ha hu ht
  apply (H _ (by simp [logCoeff]) s T ht sw).trans
  apply (mul_le_mul_of_nonneg_left est (show 0≤C/T^2 by positivity)).trans
  field_simp
  nlinarith
end MR2016

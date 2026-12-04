import MR3SmoothSeries

noncomputable section
set_option autoImplicit false
open Set Complex Filter
namespace MR2016

private lemma norm_smooth_major (X : ℝ) (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) (n : ℕ) :
    ‖smoothCoeff X f n‖≤‖smoothCoeff X (fun _ => 1) n‖ := by
  unfold smoothCoeff
  by_cases hn : n∈Nat.factoredNumbers (primesAt X)
  · simp only [indicator_of_mem hn,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_one]
    exact div_le_div_of_nonneg_right (hf n) (norm_nonneg _)
  · simp [hn]

private lemma smooth_one_mass (X : ℝ) :
    (∑' n, ‖smoothCoeff X (fun _ => 1) n‖)=‖eulerAtOne X 0 (fun _ => 1)‖ := by
  have r := (smooth_boundary X (fun _ => 1) ⟨rfl,by simp⟩ (by simp) 0).2
  have e (n : ℕ) : (‖smoothCoeff X (fun _ => 1) n‖:ℂ)=smoothCoeff X (fun _ => 1) n := by
    by_cases h : n∈Nat.factoredNumbers (primesAt X) <;> simp [smoothCoeff,h]
  rw [←r,boundarySeries]
  simp only [zero_mul,neg_zero,Complex.ofReal_zero,Complex.exp_zero,mul_one]
  have cast : ((∑' n, ‖smoothCoeff X (fun _ => 1) n‖:ℝ):ℂ)=∑' n, smoothCoeff X (fun _ => 1) n := by
    rw [Complex.ofReal_tsum]; exact tsum_congr e
  rw [←cast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]

lemma minDistance_le {X t T v : ℝ} {f : ℕ → ℝ} (hf : ∀ n, |f n|≤1) (hv : |v-t|≤T) :
    minDistance X f t T ≤ primeDistance X f v := by
  apply csInf_le
  · exact ⟨0,fun _ ⟨w,_,h⟩ => h ▸ primeDistance_nonneg _ _ _ (fun n _ => hf n)⟩
  · exact ⟨v-t,abs_le.mp hv,by ring_nf⟩

/-- Uniform horizontal control, GS (4.2) and the critical-line Euler estimate combined.
The coefficients on the left are the actual smooth-number restriction of f(n)/n. -/
theorem damped_halasz_bound : ∃ C : ℝ, 0<C ∧ ∀ X : ℝ, 2≤Real.log X →
    ∀ f : ℕ → ℝ, RealMultiplicative f → (∀ n, |f n|≤1) → ∀ a T y t : ℝ,
    0<a → 0<T → |y-t|≤T →
      ‖dampedSeries (smoothCoeff X f) (fun n => Real.log n) a y‖ ≤
        C*Real.log X*(Real.exp (-minDistance X f t (2*T))+2*a/(Real.pi*T)) := by
  obtain ⟨C,hC,H⟩ := euler_distance_bound
  refine ⟨C,hC,?_⟩
  intro X hx f hmul hf a T y t ha hT hy
  have s := (smooth_boundary X f hmul hf 0).1
  have hg (n : ℕ) : 0≤Real.log n := by cases n with
    | zero => simp
    | succ n => apply Real.log_nonneg; exact_mod_cast (Nat.succ_pos n)
  obtain ⟨v,hv,m⟩ := horizontal_centered _ _ s hg a y T t ha hT hy
  rw [(smooth_boundary X f hmul hf v).2] at m
  have b := H X hx v f hf
  have dist := minDistance_le hf hv (X := X)
  have maj := s.tsum_le_tsum (norm_smooth_major X f hf) (smooth_boundary X (fun _ => 1) ⟨rfl,by simp⟩ (by simp) 0).1
  rw [smooth_one_mass] at maj
  have one := H X hx 0 (fun _ => 1) (by simp)
  simp [primeDistance] at one
  have le : Real.exp (-primeDistance X f v)≤Real.exp (-minDistance X f t (2*T)) := Real.exp_le_exp.mpr (neg_le_neg dist)
  have pos : 0≤C*Real.log X := mul_nonneg hC.le (by linarith)
  have q : 0≤2*a/(Real.pi*T) := by positivity
  rw [mul_add]
  apply m.trans
  rw [mul_comm (C*Real.log X) (2*a/(Real.pi*T))]
  exact add_le_add (b.trans (mul_le_mul_of_nonneg_left le pos)) (mul_le_mul_of_nonneg_left (maj.trans one) q)

end MR2016

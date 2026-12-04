import MR3MeanEnergy
import MR3Dyadic

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex
namespace MR2016

/-- Original sharp, strict upper cutoff in logarithmic coordinates; no smooth-number restriction. -/
def logPrefix (X t : ℝ) (f : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, if Real.log n < x then twistedTerm f t n*(Real.log n:ℝ) else 0

private lemma damped_prefix_point (X a t : ℝ) (xp : 0<X) (ap : 0<1+a) (f : ℕ → ℝ) {x : ℝ} (hx : x ≤ Real.log X) :
    (∑' n, modulate (logCoeff X f a) t n*
      ((if (1+a)*Real.log n<(1+a)*x then Real.exp ((1+a)*Real.log n-(1+a)*x) else 0 : ℝ):ℂ))
    = (Real.exp (-((1+a)*x)):ℝ)*logPrefix X t f x := by
  have sm {n : ℕ} (hn : 0<n) (h : Real.log n<x) : n∈Nat.factoredNumbers (primesAt X) := by
    apply Nat.mem_factoredNumbers_iff_forall_le.mpr
    refine ⟨hn.ne',fun p hp pp _ => (distance_primes xp).mpr ⟨pp,?_⟩⟩
    have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    exact (show (p:ℝ)≤n by exact_mod_cast hp).trans ((Real.log_le_log_iff np xp).mp (h.le.trans hx))
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊X⌋₊) (fun n h => by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [modulate,logCoeff]
    · have up : X<(n:ℝ) := Nat.lt_of_floor_lt (show ⌊X⌋₊<n by by_contra! hh; exact h (Finset.mem_Icc.mpr ⟨hn,hh⟩))
      have nl := Real.log_le_log xp up.le
      simp [mul_lt_mul_iff_right₀ ap,not_lt.mpr (hx.trans nl)])]
  rw [logPrefix,Finset.mul_sum]
  refine Finset.sum_congr rfl fun n h => ?_
  have hn : 0<n := (Finset.mem_Icc.mp h).1
  by_cases j : Real.log n<x
  · have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    simp only [mul_lt_mul_iff_right₀ ap,j,ite_true,modulate,logCoeff,shiftedCoeff,smoothCoeff,indicator_of_mem (sm hn j),twistedTerm]
    have e : Real.exp (-(a*Real.log n))*Real.exp ((1+a)*Real.log n-(1+a)*x)= (n:ℝ)*Real.exp (-((1+a)*x)) := by
      rw [←Real.exp_add,show -(a*Real.log n)+((1+a)*Real.log n-(1+a)*x)=Real.log n+-((1+a)*x) by ring,Real.exp_add,Real.exp_log np]
    have ec := congrArg Complex.ofReal e
    simp only [Complex.ofReal_mul,Complex.ofReal_natCast] at ec
    change ((f n:ℂ)/(n:ℂ)*↑(Real.exp (-(a*Real.log n)))*↑(Real.log n)*phase (-t) n)*↑(Real.exp ((1+a)*Real.log n-(1+a)*x)) = _
    calc
      _ = ((f n:ℂ)*↑(Real.log n)*phase (-t) n/(n:ℂ))*
        (↑(Real.exp (-(a*Real.log n)))*↑(Real.exp ((1+a)*Real.log n-(1+a)*x))) := by ring
      _ = _ := by rw [ec]; field_simp [show (n:ℂ)≠0 by exact_mod_cast hn.ne']
  · simp [mul_lt_mul_iff_right₀ ap,j]

/-- Physical-space derivative energy of the *original* partial sums through X.
This is GS (3.9)–(3.10) together with the two-sided frequency estimate. -/
theorem log_prefix_energy : ∃ C K : ℝ, 0<C ∧ 0<K ∧ ∀ X : ℝ, 2≤Real.log X → 0<X →
    ∀ f : ℕ → ℝ, RealMultiplicative f → (∀ n, |f n|≤1) → ∀ a T t : ℝ, 0<a → a≤1 → 0<T →
    let U := min (1+1/a) (C*Real.log X*(Real.exp (-minDistance X f t (2*T))+2*a/(Real.pi*T)))
    (∫ x in Ioc 0 (Real.log X), (Real.exp (-((1+a)*x))*‖logPrefix X t f x‖)^2) ≤
      K*(U^2/a+1/T+1/(a^3*T^2)) := by
  obtain ⟨C,K,hC,hK,B⟩ := halasz_log_energy
  refine ⟨C,K,hC,hK,?_⟩
  intro X hX xp f hm hf a T t ha hu ht
  let c := 1+a
  have cp : 0<c := by dsimp [c]; linarith
  have c1 : 1≤c := by dsimp [c]; linarith
  let b := modulate (logCoeff X f a) t
  have sb : Summable fun n => ‖b n‖ := by
    simpa only [b,modulate,norm_mul,phase_norm,mul_one] using (logCoeff_bounds X f hf ha hu ht).1
  let Q := fun x : ℝ => ‖∑' n, b n*((if c*Real.log n<x then Real.exp (c*Real.log n-x) else 0 : ℝ):ℂ)‖^2
  let G := fun y : ℝ => ‖boundarySeries b (fun n => Real.log n) y‖^2
  have e := mellin_prefix_energy b (fun n => c*Real.log n) sb
  have scale (y : ℝ) : boundarySeries b (fun n => c*Real.log n) y=boundarySeries b (fun n => Real.log n) (c*y) := by
    apply tsum_congr; intro n; congr 4; ring
  simp_rw [scale] at e
  change 2*(∫ x, Q x) = ∫ y, G (c*y)*cauchyWeight y at e
  have gc : Continuous G := by
    apply Continuous.pow _ 2; apply Continuous.norm
    apply continuous_tsum (fun n => by fun_prop) sb; intro n v
    rw [norm_mul,Complex.norm_exp]; simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_self,Real.exp_zero,mul_one,le_refl]
  have gi : Integrable (fun y => G y*cauchyWeight y) := by
    apply (cauchyWeight_integrable.const_mul ((∑' n, ‖b n‖)^2)).mono' (by dsimp [cauchyWeight]; fun_prop)
    refine .of_forall fun v => ?_
    have nn : 0≤cauchyWeight v := by unfold cauchyWeight; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) nn)]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (boundarySeries_norm b _ sb v) 2) nn
  have dom : (∫ y, G (c*y)*cauchyWeight y) ≤ c*∫ y, G y*cauchyWeight y := by
    calc
      _ ≤ ∫ y : ℝ, c^2*(G (c*y)*cauchyWeight (c*y)) := by
        apply integral_mono_of_nonneg (.of_forall fun y => mul_nonneg (sq_nonneg _) (by unfold cauchyWeight; positivity))
          (((gi.comp_mul_left' cp.ne').const_mul (c^2))) (.of_forall fun y => ?_)
        have p : 0 < 1+y^2 := by positivity
        have q : 0 < 1+(c*y)^2 := by positivity
        have k : cauchyWeight y ≤ c^2*cauchyWeight (c*y) := by
          unfold cauchyWeight; field_simp; nlinarith [sq_nonneg (c-1)]
        nlinarith only [mul_le_mul_of_nonneg_left k (show 0≤G (c*y) from sq_nonneg _)]
      _ = _ := by rw [integral_const_mul,Measure.integral_comp_mul_left (fun y => G y*cauchyWeight y) c,abs_of_nonneg (inv_nonneg.mpr cp.le),smul_eq_mul]; field_simp
  have total : (∫ x, Q (c*x)) ≤ ∫ y, G y*cauchyWeight y := by
    rw [Measure.integral_comp_mul_left Q c,abs_of_nonneg (inv_nonneg.mpr cp.le),smul_eq_mul,←div_eq_inv_mul,div_le_iff₀ cp]
    have nn := integral_nonneg (μ := volume) (f := Q) fun _ => sq_nonneg _
    linarith [e.le.trans dom]
  have bd := B X hX f hm hf a T t ha hu ht
  simp_rw [boundary_shift] at bd
  apply le_trans _ (total.trans bd)
  have qi : Integrable Q := mellin_prefix_integrable b (fun n => c*Real.log n) sb
  have eq (x : ℝ) (hx : x∈Ioc 0 (Real.log X)) : Q (c*x)=(Real.exp (-((1+a)*x))*‖logPrefix X t f x‖)^2 := by
    dsimp only [Q,b,c]
    rw [damped_prefix_point X a t xp cp f hx.2,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [←setIntegral_congr_fun measurableSet_Ioc (fun x hx => eq x hx)]
  exact setIntegral_le_integral (qi.comp_mul_left' cp.ne') (.of_forall fun _ => sq_nonneg _)
end MR2016

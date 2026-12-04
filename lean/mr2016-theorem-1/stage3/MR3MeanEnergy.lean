import MR3Interior

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex Filter
namespace MR2016

def modulate (b : ℕ → ℂ) (t : ℝ) (n : ℕ) := b n*phase (-t) n

lemma boundary_shift (b : ℕ → ℂ) (t v : ℝ) :
    boundarySeries b (fun n => Real.log n) (t+v)=boundarySeries (modulate b t) (fun n => Real.log n) v := by
  apply tsum_congr; intro n; unfold modulate phase
  simp only [Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_add]
  rw [mul_assoc,←Complex.exp_add]; congr 2; ring

private lemma prime_series (X a t v : ℝ) (f : ℕ → ℝ) :
    logPrimePoly X a (t+v) f = boundarySeries
      (dampedCoeff (primesAt X) (fun p => ((Real.log p*f p:ℝ):ℂ)*phase (-t) p) a)
      (fun n => Real.log n) v := by
  unfold logPrimePoly boundarySeries
  rw [tsum_eq_sum (s := primesAt X) (fun n hn => by simp [dampedCoeff,hn])]
  refine Finset.sum_congr rfl fun p hp => ?_
  have pp := (Finset.mem_filter.mp hp).2.1
  have np : 0<(p:ℝ) := Nat.cast_pos.mpr pp.pos
  have ex : Real.exp (-(1+a)*Real.log p)= Real.exp (-(a*Real.log p))/(p:ℝ) := by
    rw [show -(1+a)*Real.log p= -(a*Real.log p)-Real.log p by ring,Real.exp_sub,Real.exp_log np]
  simp only [dampedCoeff,hp,ite_true,primeWave,ex,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_mul]
  have w : phase (-(t+v)) p=phase (-t) p*Complex.exp ((-(v*Real.log p):ℝ)*I) := by
    rw [phase,phase,←Complex.exp_add]; congr 1; push_cast; ring
  rw [w]; ring

lemma prime_energy_shift (X a t : ℝ) (ha : 0<a) (hu : a≤1) (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) :
    (∫ v : ℝ, ‖logPrimePoly X a (t+v) f‖^2*cauchyWeight v)≤8*cheb^2/a := by
  simp_rw [prime_series X a t _ f]
  apply mangoldt_cauchy_energy _ _ _ a ha hu
  intro p hp
  have pp := (Finset.mem_filter.mp hp).2.1
  have ln := Real.log_nonneg (show 1≤(p:ℝ) by exact_mod_cast pp.pos)
  rw [ArithmeticFunction.vonMangoldt_apply_prime pp,norm_mul,phase_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg ln]
  exact mul_le_of_le_one_right ln (hf p)

private lemma cauchy_energy_integrable (b : ℕ → ℂ) (hb : Summable fun n => ‖b n‖) (t : ℝ) :
    Integrable (fun v => ‖boundarySeries b (fun n => Real.log n) (t+v)‖^2*cauchyWeight v) := by
  have con : Continuous (boundarySeries b (fun n => Real.log n)) := by
    apply continuous_tsum (fun n => by fun_prop) hb
    intro n v; rw [norm_mul,show ‖Complex.exp ((-(v*Real.log n):ℝ)*I)‖=1 by
      rw [Complex.norm_exp]; simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,sub_self,Real.exp_zero],mul_one]
  apply (cauchyWeight_integrable.const_mul ((∑' n, ‖b n‖)^2)).mono' (by dsimp [cauchyWeight]; fun_prop)
  refine .of_forall fun v => ?_
  have p : 0≤cauchyWeight v := by unfold cauchyWeight; positivity
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) p)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (boundarySeries_norm b _ hb _) 2) p

/-- Full weighted mean-square bound for the log-weighted smooth Dirichlet series of the actual f.
The center t, the height T and the smoothing exponent a all vary uniformly. -/
theorem halasz_log_energy : ∃ C K : ℝ, 0<C ∧ 0<K ∧ ∀ X : ℝ, 2≤Real.log X →
    ∀ f : ℕ → ℝ, RealMultiplicative f → (∀ n, |f n|≤1) → ∀ a T t : ℝ, 0<a → a≤1 → 0<T →
    let U := min (1+1/a) (C*Real.log X*(Real.exp (-minDistance X f t (2*T))+2*a/(Real.pi*T)))
    (∫ v : ℝ, ‖boundarySeries (logCoeff X f a) (fun n => Real.log n) (t+v)‖^2*cauchyWeight v) ≤
      K*(U^2/a+1/T+1/(a^3*T^2)) := by
  obtain ⟨C,J,hC,hJ,H⟩ := interior_log_bound
  obtain ⟨D,hD,tail⟩ := dirichlet_high_tail
  refine ⟨C,1+2*(8*cheb^2+J^2)+192*D,hC,by positivity,?_⟩
  intro X hx f hm hf a T t ha hu ht
  dsimp only
  let b := logCoeff X f a
  let U := min (1+1/a) (C*Real.log X*(Real.exp (-minDistance X f t (2*T))+2*a/(Real.pi*T)))
  let F := fun v : ℝ => ‖boundarySeries b (fun n => Real.log n) (t+v)‖^2*cauchyWeight v
  let P := fun v : ℝ => logPrimePoly X a (t+v) f
  let I' := {v : ℝ | |v|≤T}
  have ms : MeasurableSet I' := measurableSet_le continuous_abs.measurable measurable_const
  obtain ⟨sb,sw,bd⟩ := logCoeff_bounds X f hf ha hu ht
  have fi : Integrable F := cauchy_energy_integrable b sb t
  have eqN (n : ℕ) : ‖modulate b t n‖=‖b n‖ := by rw [modulate,norm_mul,phase_norm,mul_one]
  have far : (∫ v in I'ᶜ, F v) ≤ (D/T^2)*(192*T+8/a^3) := by
    have h := tail (modulate b t) (by simp [modulate,b,logCoeff]) (by simpa only [eqN] using sb) T ht
      (by simpa only [eqN] using sw)
    simp_rw [eqN] at h
    change (∫ v in I'ᶜ, ‖boundarySeries b _ (t+v)‖^2*cauchyWeight v)≤_
    have seteq : I'ᶜ={v : ℝ | T < |v|} := by ext v; simp [I']
    simp_rw [seteq,boundary_shift]
    exact h.trans (mul_le_mul_of_nonneg_left bd (by positivity))
  have pi' : Integrable (fun v => ‖P v‖^2*cauchyWeight v) := by
    let d := fun p : ℕ => ((Real.log p*f p:ℝ):ℂ)*phase (-t) p
    have s : Summable fun n => ‖dampedCoeff (primesAt X) d a n‖ :=
      summable_of_ne_finset_zero (s := primesAt X) fun n hn => by simp [dampedCoeff,hn]
    simpa only [P,prime_series,zero_add,d] using cauchy_energy_integrable (dampedCoeff (primesAt X) d a) s 0
  have pos : 0≤U := le_min (by positivity) (by positivity [show 0≤Real.log X by linarith])
  let G := fun v : ℝ => (2*U^2)*(‖P v‖^2*cauchyWeight v+J^2*cauchyWeight v)
  have gi : Integrable G := (pi'.add (cauchyWeight_integrable.const_mul _)).const_mul _
  have nn (v : ℝ) : 0≤cauchyWeight v := by unfold cauchyWeight; positivity
  have near : (∫ v in I', F v) ≤ (2*U^2)*(8*cheb^2/a+J^2) := by
    apply le_trans (setIntegral_mono_on fi.integrableOn gi.integrableOn ms (fun v hv => ?_))
    · apply (setIntegral_le_integral gi (.of_forall fun v => by dsimp [G]; positivity [nn v])).trans
      rw [show (∫ v, G v)=(2*U^2)*((∫ v, ‖P v‖^2*cauchyWeight v)+J^2) by
        dsimp only [G]; rw [integral_const_mul,integral_add pi' (cauchyWeight_integrable.const_mul _),integral_const_mul,cauchyWeight_mass,mul_one]]
      exact mul_le_mul_of_nonneg_left (add_le_add_left (prime_energy_shift X a t ha hu f hf) _) (by positivity)
    · have h := H X hx f hm hf a T (t+v) t ha hu ht (by simpa only [add_sub_cancel_left] using (show |v|≤T from hv))
      have sq := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [mul_pow] at sq
      have aux : (‖P v‖+J)^2≤2*(‖P v‖^2+J^2) := by nlinarith [sq_nonneg (‖P v‖-J)]
      change ‖boundarySeries b _ (t+v)‖^2*cauchyWeight v≤G v
      apply (mul_le_mul_of_nonneg_right (sq.trans (mul_le_mul_of_nonneg_left aux (sq_nonneg U))) (nn v)).trans_eq
      dsimp [G]; ring
  change (∫ v, F v)≤(1+2*(8*cheb^2+J^2)+192*D)*(U^2/a+1/T+1/(a^3*T^2))
  rw [←integral_add_compl ms fi]
  apply (add_le_add near far).trans
  have z : J^2≤J^2/a := (le_div_iff₀ ha).mpr (by nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg J)])
  have core : (2*U^2)*(8*cheb^2/a+J^2) ≤ 2*(8*cheb^2+J^2)*(U^2/a) := by
    apply (mul_le_mul_of_nonneg_left (add_le_add le_rfl z) (by positivity : 0≤2*U^2)).trans_eq
    ring
  have tr : D/T^2*(192*T+8/a^3)≤192*D*(1/T+1/(a^3*T^2)) := by field_simp; nlinarith
  apply (add_le_add core tr).trans
  have p₁ : 0≤U^2/a := by positivity
  have p₂ : 0≤1/T+1/(a^3*T^2) := by positivity
  nlinarith [mul_nonneg (show 0≤2*(8*cheb^2+J^2) by positivity) p₂,mul_nonneg (show 0≤192*D by positivity) p₁]
end MR2016

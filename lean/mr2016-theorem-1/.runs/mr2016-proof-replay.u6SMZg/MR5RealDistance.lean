import MR5Harmonic

noncomputable section
set_option autoImplicit false
open Finset Set Filter
namespace MR2016

lemma harmonic_any_upper : ∃ K : ℝ, 0<K ∧ ∀ᶠ a : ℝ in atTop, ∀ b t : ℝ, a≤b →
    t≠0 → |t|≤Real.exp a → |harmonic a b t|≤K*(1+1/|t|)/a := by
  obtain ⟨K,kp,H⟩ := harmonic_local
  obtain ⟨A,hA⟩ := eventually_atTop.mp H
  refine ⟨2*K,by positivity,eventually_atTop.mpr ⟨max A 1,?_⟩⟩
  intro a large b t ab tn ht
  let D := K*(1+1/|t|)
  have dp : 0<D := by dsimp [D]; positivity
  have ap : 0<a := zero_lt_one.trans_le ((le_max_right _ _).trans large)
  have inductionStep (k : ℕ) : ∀ l : ℝ, a≤l → l≤b → b≤(2:ℝ)^k*l → |harmonic l b t|≤2*D/l := by
    induction k with
    | zero =>
      intro l al lb ub
      have z : l=b := by simpa only [pow_zero,one_mul] using (le_antisymm lb (by simpa using ub))
      subst b
      simp only [harmonic,primes]
      have nil : ((range (cutoff l)).filter (fun p : ℕ => p.Prime ∧ l<Real.log p ∧ Real.log p≤l))=∅ := by ext p; simp
      rw [nil,Finset.sum_empty,abs_zero]; exact div_nonneg (by positivity) (ap.le.trans al)
    | succ k ih =>
      intro l al lb ub
      have lp := ap.trans_le al
      have H := hA l (((le_max_left A 1).trans large).trans al)
      have height := ht.trans (Real.exp_le_exp.mpr al)
      by_cases sh : b≤2*l
      · apply (H b t lb sh tn height).trans; change D/l≤2*D/l; gcongr; linarith
      have le : 2*l≤b := le_of_not_ge sh
      have ll : l≤2*l := by linarith
      have c1 := H (2*l) t ll le_rfl tn height
      have c2 := ih (2*l) (al.trans ll) le (by rw [pow_succ] at ub; linarith only [ub,show (2:ℝ)^k*2*l=2^k*(2*l) by ring])
      rw [harmonic_add ll le]
      apply (abs_add_le ..).trans ((add_le_add c1 c2).trans_eq ?_)
      change D/l+2*D/(2*l)=2*D/l; ring
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (b/a) (by norm_num : (1:ℝ)<2)
  exact (inductionStep k a le_rfl ab ((div_le_iff₀ ap).mp hk.le)).trans_eq (by dsimp [D]; ring)

/-- Real coefficients impose an untwisted distance penalty at every height.
The remainder is an explicit difference at t and 2t. -/
theorem untwisted_distance_penalty (X t : ℝ) (f : ℕ → ℝ) (hf : ∀ p, p.Prime → |f p|≤1) :
    primeDistance X f 0/4+(harmonic 0 (Real.log X) t-harmonic 0 (Real.log X) (2*t))/3 ≤
      primeDistance X f t := by
  unfold primeDistance harmonic
  simp only [zero_mul,Real.cos_zero,mul_one,←Finset.sum_sub_distrib,Finset.sum_div,←Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro p hp
  let a := f p
  let u := t*Real.log p
  let z := Real.cos u
  have ab := abs_le.mp (hf p (Finset.mem_filter.mp hp).2.1)
  have zlo := Real.neg_one_le_cos u
  have zhi := Real.cos_le_one u
  have bd : (1-a)/4+(z-Real.cos (2*u))/3≤1-a*z := by
    rw [Real.cos_two_mul]
    change (1-a)/4+(z-(2*z^2-1))/3≤1-a*z
    have bv : a^2≤1 := by dsimp [a]; nlinarith only [mul_nonneg (by linarith only [ab.1] : 0≤1+f p) (by linarith only [ab.2] : 0≤1-f p)]
    nlinarith only [sq_nonneg (4*z-1-3*a),bv]
  rw [show 2*t*Real.log p=2*u by dsimp [u]; ring]
  change (p:ℝ)⁻¹*(1-a)/4+(z/(p:ℝ)-Real.cos (2*u)/(p:ℝ))/3≤(p:ℝ)⁻¹*(1-a*z)
  convert mul_le_mul_of_nonneg_left bd (by positivity : 0≤(p:ℝ)⁻¹) using 1
  ring

end MR2016

import MR4RamarePoly
import MR3Mertens

noncomputable section
set_option autoImplicit false
open Finset Set MeasureTheory Filter
namespace MR2016

private lemma inv_square_area {a b : ℝ} (ap : 0<a) (ab : a≤b) :
    (∫ t in a..b, (t⁻¹)^2)=a⁻¹-b⁻¹ := by
  have eq (t : ℝ) : t⁻¹^2=t^(-2:ℤ) := by simp [zpow_neg,inv_pow]
  simp_rw [eq]
  have nz : (0:ℝ)∉uIcc a b := by rw [uIcc_of_le ab]; exact fun h => ap.not_ge h.1
  rw [integral_zpow (n := -2) (.inr ⟨by norm_num,nz⟩)]
  norm_num; ring

/-- Partial summation as a lower bound. The integral from log p to h contributes
1/p minus a nonnegative boundary term. -/
lemma reciprocal_from_prefix (N : ℕ) (l h K : ℝ) (lp : 0<l) (lh : l≤h) (kn : 0≤K)
    (mass : ∀ t ∈ Set.Icc l h, t-l-K≤primeLogMass N l t) :
    Real.log (h/l)-1-K/l ≤ ∑ p ∈ primes N l h, (p:ℝ)⁻¹ := by
  classical
  let P := primes N l h
  let g := fun p : ℕ => (Set.Ioc (Real.log p) h).indicator (fun t : ℝ => (Real.log p/(p:ℝ))*t⁻¹^2)
  have hp := lp.trans_le lh
  have window (p : ℕ) (pP : p∈P) : p.Prime ∧ l<Real.log p ∧ Real.log p≤h := (Finset.mem_filter.mp pP).2
  have iw : ContinuousOn (fun t : ℝ => t⁻¹^2) (Set.Icc l h) :=
    (continuousOn_id.inv₀ fun t (ht : t∈Set.Icc l h) => (lp.trans_le ht.1).ne').pow 2
  have gi (p : ℕ) (_pP : p∈P) : IntegrableOn (g p) (Set.Ioc l h) := by
    exact ((iw.const_mul _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).indicator measurableSet_Ioc
  have area (p : ℕ) (pP : p∈P) : (∫ t in Set.Ioc l h, g p t)≤(p:ℝ)⁻¹ := by
    have pr := window p pP; have lg := lp.trans pr.2.1
    have pp : 0<(p:ℝ) := Nat.cast_pos.mpr pr.1.pos
    have sub : Set.Ioc (Real.log p) h ⊆ Set.Ioc l h := fun t ht => ⟨pr.2.1.trans ht.1,ht.2⟩
    rw [show (∫ t in Set.Ioc l h, g p t)=∫ t in Set.Ioc (Real.log p) h, (Real.log p/(p:ℝ))*t⁻¹^2 by
      dsimp [g]; rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr sub],
      integral_const_mul,←intervalIntegral.integral_of_le pr.2.2,inv_square_area lg pr.2.2]
    apply le_trans (mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr hp.le)) (div_nonneg lg.le pp.le)) (le_of_eq _)
    field_simp
  -- Use half-open prefixes t>log p; the finitely many equality points have zero measure.
  have mono : (∫ t in l..h, t⁻¹-(l+K)*t⁻¹^2) ≤ ∫ t in Set.Ioc l h, ∑ p ∈ P,g p t := by
    rw [intervalIntegral.integral_of_le lh]
    apply integral_mono_ae
      (((continuousOn_id.inv₀ fun t (ht : t∈Set.Icc l h) => (lp.trans_le ht.1).ne').sub (iw.const_mul _)).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (integrable_finsetSum P gi)
    have null : ∀ᵐ t : ℝ ∂volume.restrict (Set.Ioc l h), ∀ p ∈ P, t≠Real.log p := by
      apply ae_restrict_of_ae
      exact (Finset.eventually_all P).mpr fun p _ => by simpa only [ae_iff,not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := volume) (Real.log p))
    filter_upwards [ae_restrict_mem measurableSet_Ioc,null] with t ht ht'
    have id : (∑ p ∈ P,g p t)=primeLogMass N l t*t⁻¹^2 := by
      rw [primeLogMass,Finset.sum_mul]; unfold P primes g
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro p hpN
      by_cases v : p.Prime ∧ l<Real.log p ∧ Real.log p≤h
      · have ne := ht' p (Finset.mem_filter.mpr ⟨hpN,v⟩)
        have eq : Real.log p<t ↔ Real.log p≤t := lt_iff_le_and_ne.trans (and_iff_left ne.symm)
        simp only [v,ite_true,Set.indicator,Set.mem_Ioc,ht.2,and_true,eq,true_and]
      · have no : ¬(p.Prime ∧ l<Real.log p ∧ Real.log p≤t) := fun h => v ⟨h.1,h.2.1,h.2.2.trans ht.2⟩
        simp only [v,no,ite_false]
    rw [id]
    have b := mul_le_mul_of_nonneg_right (mass t ⟨ht.1.le,ht.2⟩) (sq_nonneg t⁻¹)
    have tp := lp.trans ht.1
    calc t⁻¹-(l+K)*t⁻¹^2 = (t-l-K)*t⁻¹^2 := by field_simp; ring
         _ ≤ _ := b
  have fI : IntervalIntegrable (fun t : ℝ => t⁻¹) volume l h := by
    apply ContinuousOn.intervalIntegrable; rw [uIcc_of_le lh]; exact continuousOn_id.inv₀ fun t ht => (lp.trans_le ht.1).ne'
  have sI : IntervalIntegrable (fun t : ℝ => t⁻¹^2) volume l h := by apply ContinuousOn.intervalIntegrable; rwa [uIcc_of_le lh]
  rw [intervalIntegral.integral_sub fI (sI.const_mul _),integral_inv (by rw [uIcc_of_le lh]; exact fun h => lp.not_ge h.1),intervalIntegral.integral_const_mul,inv_square_area lp lh,
    integral_finsetSum P gi] at mono
  apply le_trans _ (mono.trans (Finset.sum_le_sum area))
  have lp2 : (l+K)*(l⁻¹-h⁻¹) ≤ 1+K/l := (mul_le_mul_of_nonneg_left (sub_le_self _ (inv_nonneg.mpr hp.le)) (by linarith : 0≤l+K)).trans_eq (by field_simp)
  linarith

/-- Mertens mass for ANY auxiliary interval inside the Stage 3 log-prime window. -/
theorem auxiliary_mertens : ∃ C : ℝ, 0≤C ∧ ∀ᶠ L : ℝ in atTop, ∀ l h : ℝ,
    L^((49:ℝ)/64)≤l → l≤h → h≤L → Real.log (h/l)-C ≤ ∑ p ∈ primes (cutoff L) l h, (p:ℝ)⁻¹ := by
  obtain ⟨K,kn,H⟩ := prime_log_block_mass
  refine ⟨1+2*K,by linarith,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with L hK L1
  intro l h low lh up
  let a := L^((49:ℝ)/64)
  have l1 : 1≤l := (Real.one_le_rpow L1 (by norm_num : (0:ℝ)≤49/64)).trans low
  have lp := zero_lt_one.trans_le l1
  have eq (t : ℝ) (lt : l≤t) : primeLogMass (cutoff L) a t =
      primeLogMass (cutoff L) a l+primeLogMass (cutoff L) l t := by
    have discr : Disjoint (primes (cutoff L) a l) (primes (cutoff L) l t) := Finset.disjoint_left.mpr
      fun p h1 h2 => (Finset.mem_filter.mp h2).2.2.1.not_ge (Finset.mem_filter.mp h1).2.2.2
    have union : primes (cutoff L) a l ∪ primes (cutoff L) l t=primes (cutoff L) a t := by
      ext p; simp only [Finset.mem_union,primes,Finset.mem_filter]; constructor
      · rintro (⟨n,pr,z,k⟩|⟨n,pr,z,k⟩); exact ⟨n,pr,z,k.trans lt⟩; exact ⟨n,pr,low.trans_lt z,k⟩
      · rintro ⟨n,pr,z,k⟩; by_cases v : Real.log p≤l
        · exact Or.inl ⟨n,pr,z,v⟩
        · exact Or.inr ⟨n,pr,lt_of_not_ge v,k⟩
    rw [primeLogMass,←union,Finset.sum_union discr]; rfl
  apply le_trans _ (reciprocal_from_prefix (cutoff L) l h (2*K) lp lh (by positivity) (fun t ht => by
    have u := (abs_le.mp (hK t ⟨low.trans ht.1,ht.2.trans up⟩)).1
    have v := (abs_le.mp (hK l ⟨low,lh.trans up⟩)).2
    rw [←show a=L^((49:ℝ)/64) from rfl,eq t ht.1] at u
    dsimp only [a] at *; linarith))
  linarith [div_le_self (by positivity : 0≤2*K) l1]
end MR2016

import SharpEstimate
import Mathlib.NumberTheory.LSeries.PrimesInAP

noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory
namespace MR2016

def nonprime (n : ℕ) : ℝ := (if n.Prime then 0 else ArithmeticFunction.vonMangoldt n)/n
lemma nonprime_sum : Summable nonprime := by
  unfold nonprime
  have h (n : ℕ) : (n:ZMod 1)=0 := Subsingleton.elim .. 
  simpa only [ArithmeticFunction.vonMangoldt.residueClass,Set.indicator,
    Set.mem_ofPred_eq,h,ite_true] using ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (0 : ZMod 1)

def primes (N : ℕ) (lo hi : ℝ) := (Finset.range N).filter fun p : ℕ => p.Prime ∧ lo<Real.log p ∧ Real.log p≤hi
lemma prime_cut (N : ℕ) (u lo hi : ℝ) (h : lo≤hi) :
    ‖∑ p ∈ primes N lo hi, recip u p‖ ≤ ‖sharp N u lo hi‖ + ∑' n, nonprime n := by
  let R := (Finset.range N).filter fun p : ℕ => ¬p.Prime ∧ lo<Real.log p ∧ Real.log p≤hi
  have e : sharp N u lo hi = (∑ p ∈ primes N lo hi, recip u p) + ∑ p ∈ R, recip u p := by
    simp only [sharp,prefixSum,primes,R,Finset.sum_filter,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro n _
    by_cases h1 : Real.log n≤lo
    · simp [h1,h1.trans h,not_lt.mpr h1]
    · by_cases h2 : Real.log n≤hi <;> by_cases hp : n.Prime <;> simp [h1,lt_of_not_ge h1,h2,hp]
  have en : ‖∑ p ∈ R, recip u p‖ ≤ ∑' n, nonprime n := by
    calc
      _ ≤ _ := norm_sum_le _ _
      _ = ∑ n ∈ R, nonprime n := Finset.sum_congr rfl fun n hn => by
        simp [recip_norm,nonprime,(Finset.mem_filter.mp hn).2.1]
      _ ≤ _ := nonprime_sum.sum_le_tsum R fun n _ => by
        unfold nonprime; split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
  calc
    _ = ‖sharp N u lo hi-(∑ p ∈ R, recip u p)‖ := by rw [e,add_sub_cancel_right]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add le_rfl en)

def harmonic (lo hi u : ℝ) : ℝ :=
  ∑ p ∈ primes (cutoff hi) lo hi, Real.cos (u*Real.log p)/(p:ℝ)

/-- Layer-cake partial summation of the positive decreasing weight 1/log p. -/
private theorem abel (N : ℕ) (u lo hi K : ℝ) (hl : 0<lo) (hh : lo≤hi)
    (bd : ∀ t ∈ Icc lo hi, ‖∑ p ∈ primes N lo t, recip u p‖ ≤ K) :
    ‖∑ p ∈ primes N lo hi, ((Real.log p)⁻¹:ℝ) • recip u p‖ ≤ lo⁻¹*K := by
  let P := primes N lo hi
  let f := fun (p : ℕ) => (Ioc (0:ℝ) (Real.log p)⁻¹).indicator (fun _ : ℝ => recip u p)
  have li (p : ℕ) : IntervalIntegrable (f p) volume 0 lo⁻¹ :=
    ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc).intervalIntegrable
  have eval (p : ℕ) (h : p ∈ P) : (∫ r in (0:ℝ)..lo⁻¹, f p r) = ((Real.log p)⁻¹:ℝ) • recip u p := by
    have j := (Finset.mem_filter.mp h).2.2.1
    have jp : 0<Real.log p := hl.trans j
    have sub : Ioc (0:ℝ) (Real.log p)⁻¹ ⊆ Ioc 0 lo⁻¹ := Ioc_subset_Ioc le_rfl (inv_anti₀ hl j.le)
    rw [intervalIntegral.integral_of_le (inv_nonneg.mpr hl.le)]
    unfold f
    rw [setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr sub,integral_const,
      Measure.real,Measure.restrict_apply_univ,←Measure.real,Real.volume_real_Ioc_of_le (inv_nonneg.mpr jp.le),sub_zero]
  have integ : (∫ r in (0:ℝ)..lo⁻¹, ∑ p ∈ P, f p r) = ∑ p ∈ P, ((Real.log p)⁻¹:ℝ) • recip u p := by
    rw [intervalIntegral.integral_finsetSum (fun p _ => li p)]
    exact Finset.sum_congr rfl eval
  rw [←integ]
  have est := intervalIntegral.norm_integral_le_of_norm_le_const (f := fun r => ∑ p ∈ P, f p r)
    (a := 0) (b := lo⁻¹) (C := K) (fun r hr => by
      rw [uIoc_of_le (inv_nonneg.mpr hl.le)] at hr
      have rp : 0<r := hr.1
      have hh' : lo≤r⁻¹ := (le_inv_comm₀ hl rp).mpr hr.2
      let t := min hi r⁻¹
      have he : (∑ p ∈ P, f p r) = ∑ p ∈ primes N lo t, recip u p := by
        simp only [P,primes,Finset.sum_filter,f,Set.indicator,Set.mem_Ioc,t,le_min_iff]
        apply Finset.sum_congr rfl; intro p _
        by_cases hp : p.Prime
        · have j : 0<Real.log p := Real.log_pos (by exact_mod_cast hp.one_lt)
          simp [hp,rp,le_inv_comm₀ rp j,ite_and]
        · simp [hp]
      rw [he]; exact bd t ⟨le_min hh hh',min_le_left ..⟩)
  simpa only [sub_zero,abs_of_nonneg (inv_nonneg.mpr hl.le),mul_comm K] using est

private lemma harmonic_le (N : ℕ) (u lo hi K : ℝ) (hl : 0<lo) (hh : lo≤hi)
    (bd : ∀ t ∈ Icc lo hi, ‖∑ p ∈ primes N lo t, recip u p‖ ≤ K) :
    |∑ p ∈ primes N lo hi, Real.cos (u*Real.log p)/(p:ℝ)| ≤ lo⁻¹*K := by
  let z := ∑ p ∈ primes N lo hi, ((Real.log p)⁻¹:ℝ) • recip u p
  have e : z.re = ∑ p ∈ primes N lo hi, Real.cos (u*Real.log p)/(p:ℝ) := by
    simp only [z,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro p hp
    have pp := (Finset.mem_filter.mp hp).2.1
    have ln : Real.log p ≠ 0 := (Real.log_pos (by exact_mod_cast pp.one_lt)).ne'
    have ph : (phase u p).re=Real.cos (u*Real.log p) := by
      unfold phase
      rw [show I*↑u*(Real.log p:ℝ)= (↑(u*Real.log p):ℂ)*I by push_cast; ring,
        Complex.exp_ofReal_mul_I_re]
    simp only [recip,coeff,ArithmeticFunction.vonMangoldt_apply_prime pp,← Complex.ofReal_natCast,
      ←Complex.ofReal_div,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,ph]
    field_simp
  rw [←e]
  exact (Complex.abs_re_le_norm _).trans (abel N u lo hi K hl hh bd)

lemma localError_mono {a C U lo t hi : ℝ} (ha : 0<a) (hc : 0<C) (hU : 1≤U) (ht : t≤hi) :
    0≤localError a C U lo t ∧ localError a C U lo t≤localError a C U lo hi := by
  have den := one_le_vkDen (by linarith : 0≤U)
  have hl := Real.log_nonneg (by linarith : 1≤U+2)
  have hm : 0 ≤ mass := tsum_nonneg fun _ => norm_nonneg _
  dsimp [localError,stripBound]
  constructor
  · positivity
  · gcongr

def harmonicBound (a C U lo hi : ℝ) :=
  lo⁻¹*((endpointCost+2*poleSize 0+(hi-lo)*localError a C U lo hi)/mollMass+∑' n, nonprime n)

theorem harmonic_vk : ∃ a C : ℝ, 0<a ∧ a≤1/8 ∧ 0<C ∧
    ∀ U lo hi u : ℝ, 1≤U → 0<lo → lo≤hi → 1≤|u| → |u|≤U/2 →
      |harmonic lo hi u| ≤ harmonicBound a C U lo hi := by
  obtain ⟨a,C,ha,h8,hC,est⟩ := sharp_vk
  refine ⟨a,C,ha,h8,hC,?_⟩
  intro U lo hi u hU hl hh hu hu'
  apply harmonic_le _ _ _ _ _ hl hh
  intro t ht
  have hN : cutoff t≤cutoff hi := Nat.add_le_add_right (Nat.floor_le_floor (Real.exp_le_exp.mpr ht.2)) 1
  have h := prime_cut (cutoff hi) u lo t ht.1
  rw [sharp_stable ht.1 hN] at h
  have ⟨ep,em⟩ := localError_mono (lo := lo) ha hC hU ht.2
  refine h.trans (add_le_add ?_ le_rfl)
  apply (est U lo t u hU hl.le ht.1 hu hu').trans
  gcongr
  · exact mollMass_pos.le
  · exact ht.2

theorem two_prime_harmonics : ∃ a C : ℝ, 0<a ∧ a≤1/8 ∧ 0<C ∧
    ∀ U lo hi α : ℝ, 1≤U → 0<lo → lo≤hi → 1≤|α| → 8*|α|≤U →
      |harmonic lo hi (2*α)| ≤ harmonicBound a C U lo hi ∧
      |harmonic lo hi (4*α)| ≤ harmonicBound a C U lo hi := by
  obtain ⟨a,C,ha,h8,hC,est⟩ := harmonic_vk
  refine ⟨a,C,ha,h8,hC,?_⟩
  intro U lo hi α hU hl hh ha' hα
  constructor <;> apply est U lo hi _ hU hl hh <;> rw [abs_mul] <;> norm_num <;> linarith

end MR2016

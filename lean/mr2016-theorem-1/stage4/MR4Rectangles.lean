import MR4RamarePoly

noncomputable section
set_option autoImplicit false
open Finset Complex
namespace MR2016

def rectCoeff (X lo hi : ℝ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (Y : ℕ → ℝ) (n : ℕ) : ℂ :=
  ∑ p ∈ blockDivisors (intervalPrimes lo hi) n,
    if n/p∈dyadicNaturals (X/Y p) then (f p:ℂ)*cofactorCoeff B f lo hi (n/p) else 0

/-- Regroup the products of the prime and cofactor polynomials by their integer index. -/
lemma rect_group (X lo hi t : ℝ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (Y : ℕ → ℝ) (S : Finset ℕ)
    (hhi : 0≤ hi) (cover : ∀ p ∈ intervalPrimes lo hi, ∀ m ∈ dyadicNaturals (X/Y p), p*m∈S) :
    (∑ p ∈ intervalPrimes lo hi, ((f p:ℂ)/(p:ℂ)^(1+(t:ℂ)*I))*cofactorPoly (X/Y p) lo hi t B f) =
    dirBlock S (rectCoeff X lo hi B f Y) t := by
  classical
  let s := 1+(t:ℂ)*I
  let P := intervalPrimes lo hi
  let a := cofactorCoeff B f lo hi
  unfold dirBlock rectCoeff
  simp_rw [Finset.sum_div,blockDivisors,Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro p hp
  have pp := ((mem_intervalPrimes hhi).mp hp).1.pos
  let M := dyadicNaturals (X/Y p)
  let U := M.image (fun m => p*m)
  have sub : U⊆S := by intro n hn; obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hn; exact cover p hp m hm
  have off (n : ℕ) (_ : n∈S) (h : n∉U) :
      (if p∣n then (if n/p∈M then (f p:ℂ)*a (n/p) else 0)/(n:ℂ)^s else 0)=0 := by
    by_cases dv : p∣n
    · have absent : n/p∉M := fun hm => h (Finset.mem_image.mpr ⟨_,hm,Nat.mul_div_cancel' dv⟩)
      simp [dv,absent]
    · simp [dv]
  change _ = ∑ n ∈ S, if p∣n then (if n/p∈M then (f p:ℂ)*a (n/p) else 0)/(n:ℂ)^s else 0
  rw [←Finset.sum_subset sub off,Finset.sum_image (fun x _ y _ eq => Nat.eq_of_mul_eq_mul_left pp eq)]
  rw [cofactor_eq]; unfold dirBlock; rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have mm : m∈M := hm
  simp only [dvd_mul_right,ite_true,Nat.mul_div_cancel_left _ pp,mm,Nat.cast_mul,Complex.natCast_mul_natCast_cpow]
  dsimp [a,s]; ring

lemma rectangle_support (X lo hi R : ℝ) (xp : 0< X) (hhi : 0≤ hi) (Y : ℕ → ℝ)
    (scale : ∀ p ∈ intervalPrimes lo hi, 0< Y p ∧ Y p≤(p:ℝ) ∧ (p:ℝ)≤ R*Y p)
    (p : ℕ) (hp : p∈intervalPrimes lo hi) (m : ℕ) (hm : m∈dyadicNaturals (X/Y p)) :
    X≤((p*m:ℕ):ℝ) ∧ ((p*m:ℕ):ℝ)≤2*X*R := by
  have h := scale p hp
  have mp := (mem_dyadic _ (div_nonneg xp.le h.1.le) m).mp hm
  have pp := ((mem_intervalPrimes hhi).mp hp).1.pos
  have yp := h.1
  have pc : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  push_cast
  constructor
  · calc X = Y p*(X/Y p) := by field_simp
         _ ≤ _ := mul_le_mul h.2.1 mp.1 (by positivity) (by positivity)
  · calc _ ≤ (R*Y p)*(2*(X/Y p)) := mul_le_mul h.2.2 mp.2 (by positivity) (by linarith [h.2.2])
         _ = _ := by field_simp

private lemma denom (lo hi : ℝ) (hhi : 0≤ hi) (n : ℕ) (np : 0< n) (p : ℕ)
    (hp : p∈blockDivisors (intervalPrimes lo hi) n) :
    (blockDivisors (intervalPrimes lo hi) n).card ≤ primeCountIn lo hi (n/p)+1 := by
  obtain ⟨pp,dv⟩ := Finset.mem_filter.mp hp
  have pr := ((mem_intervalPrimes hhi).mp pp).1
  have eq : p*(n/p)=n := Nat.mul_div_cancel' dv
  have qp : 0< n/p := Nat.div_pos (Nat.le_of_dvd np dv) pr.pos
  rw [interval_divisor_count hhi np]
  conv_lhs => rw [←eq]
  simp only [primeCountIn,Nat.primeFactors_mul pr.ne_zero qp.ne',pr.primeFactors,Finset.filter_union]
  apply (Finset.card_union_le ..).trans
  have one := Finset.card_le_card (Finset.filter_subset (fun q : ℕ => lo≤(q:ℝ) ∧ (q:ℝ)≤ hi) {p})
  simp only [Finset.card_singleton] at one; omega

/-- Changing the cofactor scale costs at most one per coefficient, uniformly
in the number of prime divisors. -/
lemma rect_coeff_diff (X lo hi : ℝ) (hhi : 0≤ hi) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (hf : PositiveMultiplicative f)
    (Y Z : ℕ → ℝ) (n : ℕ) (np : 0< n) :
    ‖rectCoeff X lo hi B f Y n-rectCoeff X lo hi B f Z n‖≤1 := by
  let D := blockDivisors (intervalPrimes lo hi) n
  by_cases empty : D=∅
  · simp only [rectCoeff,show blockDivisors (intervalPrimes lo hi) n=∅ from empty,Finset.sum_empty,sub_self,norm_zero,zero_le_one]
  have hD : 0<(D.card:ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr empty))
  unfold rectCoeff; rw [←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _p ∈ D, 1/(D.card:ℝ) := by
      refine Finset.sum_le_sum fun p hp => ?_
      obtain ⟨pP,dv⟩ := Finset.mem_filter.mp hp
      have pp := ((mem_intervalPrimes hhi).mp pP).1.pos
      have mp := Nat.div_pos (Nat.le_of_dvd np dv) pp
      have den := denom lo hi hhi n np p hp
      have dr : (D.card:ℝ) ≤ (primeCountIn lo hi (n/p):ℝ)+1 := by exact_mod_cast den
      have coeff : ‖(f p:ℂ)*cofactorCoeff B f lo hi (n/p)‖≤1/D.card := by
        rw [cofactorCoeff,norm_mul,norm_div,←Nat.cast_succ,Complex.norm_natCast,Nat.cast_succ,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,mul_div_assoc']
        apply div_le_div₀ zero_le_one _ hD dr
        simpa only [one_mul] using mul_le_mul (hf.2.2 p pp) (sift_bounded B f hf mp) (abs_nonneg _) zero_le_one
      split_ifs <;> simp only [sub_zero,zero_sub,norm_neg,sub_self,norm_zero] <;> first | exact coeff | positivity
    _ = 1 := by simp [nsmul_eq_mul,hD.ne']
end MR2016

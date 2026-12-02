import MR4SieveMask

noncomputable section
set_option autoImplicit false
open Finset Complex
namespace MR2016

def intervalPrimes (lo hi : ℝ) := (Finset.Icc ⌈lo⌉₊ ⌊hi⌋₊).filter Nat.Prime

lemma mem_intervalPrimes {lo hi : ℝ} (hhi : 0≤ hi) {p : ℕ} :
    p∈intervalPrimes lo hi ↔ p.Prime ∧ lo≤(p:ℝ) ∧ (p:ℝ)≤ hi := by
  simp only [intervalPrimes,Finset.mem_filter,Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff hhi]; tauto

lemma interval_divisor_count {lo hi : ℝ} (hhi : 0≤ hi) {n : ℕ} (np : 0< n) :
    (blockDivisors (intervalPrimes lo hi) n).card=primeCountIn lo hi n := by
  unfold primeCountIn; congr 1
  ext p; simp only [blockDivisors,Finset.mem_filter,mem_intervalPrimes hhi,Nat.mem_primeFactors_of_ne_zero np.ne']; tauto

private lemma unaffected (B : List (ℝ × ℝ)) {p m : ℕ} (pp : p.Prime) (mp : 0< m)
    (outside : ∀ r ∈ B, ¬(r.1≤(p:ℝ) ∧ (p:ℝ)≤ r.2)) :
    meetsBlocks B (p*m)=meetsBlocks B m := by
  induction B with
  | nil => rfl
  | cons r B ih =>
    have out := outside r List.mem_cons_self
    have h : primeCountIn r.1 r.2 (p*m)=primeCountIn r.1 r.2 m := by
      simp only [primeCountIn,Nat.primeFactors_mul pp.ne_zero mp.ne',Nat.Prime.primeFactors pp,Finset.filter_union]
      have empty : ({p}:Finset ℕ).filter (fun q : ℕ => r.1≤(q:ℝ) ∧ (q:ℝ)≤r.2)=∅ := by ext q; simp; intro h; subst q; exact fun l => lt_of_not_ge (fun u => out ⟨l,u⟩)
      rw [empty,Finset.empty_union]
    change (decide (0< primeCountIn r.1 r.2 (p*m)) && meetsBlocks B (p*m))=_
    rw [h,ih (fun s hs => outside s (List.mem_cons_of_mem _ hs))]; rfl

private lemma product_sift {lo hi : ℝ} (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (hf : PositiveMultiplicative f)
    (hhi : 0≤ hi) (outside : ∀ p ∈ intervalPrimes lo hi, ∀ r ∈ B, ¬(r.1≤(p:ℝ) ∧ (p:ℝ)≤ r.2))
    (p : ℕ) (hp : p∈intervalPrimes lo hi) (m : ℕ) (free : ¬p∣m) :
    sift ((lo,hi)::B) f (p*m) = f p*sift B f m := by
  have pp := ((mem_intervalPrimes hhi).mp hp).1
  have mp : 0< m := Nat.pos_of_ne_zero (by rintro rfl; exact free (dvd_zero _))
  have large : 0< primeCountIn lo hi (p*m) := by
    rw [←interval_divisor_count hhi (Nat.mul_pos pp.pos mp)]
    exact Finset.card_pos.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,dvd_mul_right ..⟩⟩
  have eq : meetsBlocks ((lo,hi)::B) (p*m)=meetsBlocks B m := by
    change (decide (0< primeCountIn lo hi (p*m)) && meetsBlocks B (p*m))=_
    simp [large,unaffected B pp mp (outside p hp)]
  unfold sift; rw [eq,hf.2.1 p m pp.pos mp (pp.coprime_iff_not_dvd.mpr free)]
  split <;> simp_all

/-- A change of variables between a dyadic interval of cofactors and its multiples. -/
lemma multiples_dyadic (X : ℝ) (xp : 0< X) (p : ℕ) (pp : 0< p) :
    (dyadicNaturals (X/p)).image (fun m => p*m)=(dyadicNaturals X).filter (p∣·) := by
  have pr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
  ext n; constructor
  · intro h; obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l,u⟩ := (mem_dyadic _ (div_nonneg xp.le pr.le) m).mp hm
    refine Finset.mem_filter.mpr ⟨(mem_dyadic _ xp.le _).mpr ⟨?_,?_⟩,dvd_mul_right ..⟩ <;> push_cast
    · linarith [(div_le_iff₀ pr).mp l]
    · rw [←mul_div_assoc,le_div_iff₀ pr] at u; linarith
  · intro h; obtain ⟨hn,hd⟩ := Finset.mem_filter.mp h
    obtain ⟨m,rfl⟩ := hd
    refine Finset.mem_image.mpr ⟨m,(mem_dyadic _ (div_nonneg xp.le pr.le) _).mpr ?_,rfl⟩
    have v := (mem_dyadic _ xp.le _).mp hn
    push_cast at v
    rw [div_le_iff₀ pr,←mul_div_assoc,le_div_iff₀ pr]; constructor <;> linarith [v.1,v.2]

def repeatedCoeff (lo hi : ℝ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (n : ℕ) : ℂ :=
  squareRemainder (intervalPrimes lo hi) (fun k => (sift ((lo,hi)::B) f k:ℂ))
    (fun k => (sift B f k:ℂ)) (fun p => (f p:ℂ)) n

/-- Exact single-block Ramaré factorization of the Proposition 1 polynomial,
including its repeated-prime correction, at real X and real frequency t. -/
theorem main_ramare_exact (X lo hi t : ℝ) (xp : 0< X) (hhi : 0≤ hi) (B : List (ℝ × ℝ)) (f : ℕ → ℝ)
    (hf : PositiveMultiplicative f)
    (outside : ∀ p ∈ intervalPrimes lo hi, ∀ r ∈ B, ¬(r.1≤(p:ℝ) ∧ (p:ℝ)≤ r.2)) :
    mainPoly X t ((lo,hi)::B) f =
    (∑ p ∈ intervalPrimes lo hi, ((f p:ℂ)/(p:ℂ)^(1+(t:ℂ)*I))*cofactorPoly (X/p) lo hi t B f) +
      dirBlock (dyadicNaturals X) (repeatedCoeff lo hi B f) t := by
  let P := intervalPrimes lo hi
  let S := dyadicNaturals X
  let a := fun k : ℕ => (sift ((lo,hi)::B) f k:ℂ)
  let b := fun k : ℕ => (sift B f k:ℂ)
  let c := fun p : ℕ => (f p:ℂ)
  let s := 1+(t:ℂ)*I
  let w := fun n : ℕ => 1/(n:ℂ)^s
  have pr (p : ℕ) (hp : p∈P) := ((mem_intervalPrimes hhi).mp hp).1
  have np (n : ℕ) (hn : n∈S) : 0< n := Nat.cast_pos.mp (xp.trans_le ((mem_dyadic X xp.le n).mp hn).1)
  have id := ramare_window P S pr a b c w (fun p hp m hm => by dsimp [a,b,c]; exact_mod_cast product_sift B f hf hhi outside p hp m hm)
  rw [correction_sum_eq] at id
  have eq1 : mainPoly X t ((lo,hi)::B) f=∑ n ∈ S,w n*a n := by
    unfold mainPoly dyadicF; apply Finset.sum_congr rfl; intro n _; dsimp [w,a,s]; ring
  have zero : (∑ n ∈ S.filter (fun n => (blockDivisors P n).card=0), w n*a n)=0 := by
    apply Finset.sum_eq_zero; intro n hn
    obtain ⟨h,z⟩ := Finset.mem_filter.mp hn
    rw [interval_divisor_count hhi (np n h)] at z
    have no : meetsBlocks ((lo,hi)::B) n=false := by simp [meetsBlocks,z]
    simp [a,sift,no]
  rw [eq1,id,zero,zero_add]
  congr 1
  · apply Finset.sum_congr rfl; intro p hp
    have pp := (pr p hp).pos
    have prr : 0<(p:ℝ) := Nat.cast_pos.mpr pp
    rw [←multiples_dyadic X xp p pp,Finset.sum_image (fun m _ n _ eq => Nat.eq_of_mul_eq_mul_left pp eq),cofactor_eq]
    unfold dirBlock; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro m hm
    have mp := Nat.cast_pos.mp ((div_pos xp prr).trans_le ((mem_dyadic _ (div_nonneg xp.le prr.le) m).mp hm).1)
    rw [Nat.mul_div_cancel_left _ pp,interval_divisor_count hhi mp]
    dsimp [w,b,c,s,cofactorCoeff]; rw [Nat.cast_mul,Complex.natCast_mul_natCast_cpow]; ring
  · apply Finset.sum_congr rfl; intro n _; dsimp [w,a,b,c,repeatedCoeff,s,P]; ring
end MR2016

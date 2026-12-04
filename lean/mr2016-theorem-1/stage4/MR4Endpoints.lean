import MR4Rectangles

noncomputable section
set_option autoImplicit false
open Finset Complex MeasureTheory
namespace MR2016

def natWindow (a b : ℝ) := Finset.Icc ⌈a⌉₊ ⌊b⌋₊

lemma mem_natWindow {a b : ℝ} (hb : 0≤b) {n : ℕ} : n∈natWindow a b ↔ a≤(n:ℝ) ∧ (n:ℝ)≤b := by
  simp only [natWindow,Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff hb]

lemma natWindow_card {a b : ℝ} (ha : 0≤a) (hab : a≤b) : ((natWindow a b).card:ℝ)≤b-a+1 := by
  rw [natWindow,Nat.card_Icc]
  by_cases h : ⌈a⌉₊≤⌊b⌋₊+1
  · rw [Nat.cast_sub h,Nat.cast_add_one]; linarith [Nat.floor_le (ha.trans hab),Nat.le_ceil a]
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),Nat.cast_zero]; linarith

def endWindows (X R : ℝ) := natWindow X (X*R) ∪ natWindow (2*X) (2*X*R)

lemma endWindows_card {X R : ℝ} (xp : 0<X) (r1 : 1≤R) :
    ((endWindows X R).card:ℝ) ≤ 3*X*(R-1)+2 := by
  have xR := le_mul_of_one_le_right xp.le r1
  have xxR := le_mul_of_one_le_right (by positivity : 0≤2*X) r1
  have c1 := natWindow_card xp.le xR
  have c2 := natWindow_card (by positivity : 0≤2*X) xxR
  apply le_trans (by exact_mod_cast Finset.card_union_le (natWindow X (X*R)) (natWindow (2*X) (2*X*R)) :
    ((endWindows X R).card:ℝ) ≤ ((natWindow X (X*R)).card:ℝ)+((natWindow (2*X) (2*X*R)).card:ℝ))
  linarith

lemma endpoint_coeff_support (X lo hi R : ℝ) (xp : 0<X) (r1 : 1≤R) (hhi : 0≤hi) (B : List (ℝ × ℝ))
    (f : ℕ → ℝ) (Y : ℕ → ℝ) (scale : ∀ p ∈ intervalPrimes lo hi, 0<Y p ∧ Y p≤(p:ℝ) ∧ (p:ℝ)≤R*Y p)
    {n : ℕ} (hn : n∈natWindow X (2*X*R)) (out : n∉endWindows X R) :
    rectCoeff X lo hi B f (fun p => (p:ℝ)) n = rectCoeff X lo hi B f Y n := by
  have rp : 0<R := zero_lt_one.trans_le r1
  have nrange := (mem_natWindow (by positivity)).mp hn
  have low : X*R≤(n:ℝ) := by
    by_contra! l; exact out (Finset.mem_union_left _ ((mem_natWindow (by positivity)).mpr ⟨nrange.1,l.le⟩))
  have high : (n:ℝ)≤2*X := by
    by_contra! l; exact out (Finset.mem_union_right _ ((mem_natWindow (by positivity)).mpr ⟨l.le,nrange.2⟩))
  apply Finset.sum_congr rfl; intro p hp
  obtain ⟨pP,dv⟩ := Finset.mem_filter.mp hp
  have pp : 0<(p:ℝ) := Nat.cast_pos.mpr ((mem_intervalPrimes hhi).mp pP).1.pos
  have mult : ((n/p:ℕ):ℝ)*(p:ℝ)=n := by exact_mod_cast Nat.div_mul_cancel dv
  have s := scale p pP
  have yp := s.1
  have m0 : 0≤((n/p:ℕ):ℝ) := by positivity
  have m1 : n/p∈dyadicNaturals (X/p) := by
    rw [mem_dyadic _ (by positivity),div_le_iff₀ pp,←mul_div_assoc,le_div_iff₀ pp,mult]; exact ⟨nrange.1,high⟩
  have m2 : n/p∈dyadicNaturals (X/Y p) := by
    rw [mem_dyadic _ (by positivity),div_le_iff₀ yp,←mul_div_assoc,le_div_iff₀ yp]
    constructor
    · have bound := mul_le_mul_of_nonneg_left s.2.2 m0
      apply (mul_le_mul_iff_of_pos_right rp).mp
      linarith only [low,mult,bound,show ((n/p:ℕ):ℝ)*(R*Y p)=(((n/p:ℕ):ℝ)*Y p)*R by ring]
    · exact (mul_le_mul_of_nonneg_left s.2.1 m0).trans (mult.le.trans high)
  simp only [m1,m2,ite_true]

def edgePoly (X lo hi R : ℝ) (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (Y : ℕ → ℝ) :=
  dirBlock (natWindow X (2*X*R)) (fun n => rectCoeff X lo hi B f (fun p => (p:ℝ)) n - rectCoeff X lo hi B f Y n)

/-- The two dyadic boundary strips from §5 Lemma 12. R represents exp(1/H). -/
theorem ramare_endpoint_mean : ∃ C : ℝ, 0<C ∧ ∀ X lo hi R T : ℝ,
    0<X → 0≤hi → 1≤R → R≤2 → 0≤T →
    ∀ (B : List (ℝ × ℝ)) (f : ℕ → ℝ) (Y : ℕ → ℝ), PositiveMultiplicative f →
    (∀ p ∈ intervalPrimes lo hi, 0<Y p ∧ Y p≤(p:ℝ) ∧ (p:ℝ)≤R*Y p) →
    (∫ t in (-T)..T, ‖edgePoly X lo hi R B f Y t‖^2) ≤ C*(1+T/X)*(R-1+1/X) := by
  obtain ⟨K,kp,mean⟩ := dirBlock_mean
  refine ⟨12*(K+1),by positivity,?_⟩
  intro X lo hi R T xp hhi r1 r2 tp B f Y hf scale
  let S := natWindow X (2*X*R)
  let E := endWindows X R
  let c := fun n => rectCoeff X lo hi B f (fun p => (p:ℝ)) n - rectCoeff X lo hi B f Y n
  have rp := zero_lt_one.trans_le r1
  have range {n : ℕ} (h : n∈S) := (mem_natWindow (by positivity : 0≤2*X*R)).mp h
  have sub : S ⊆ Finset.Icc 1 ⌊2*X*R⌋₊ := fun n h => Finset.mem_Icc.mpr ⟨Nat.cast_pos.mp (xp.trans_le (range h).1),(Finset.mem_Icc.mp h).2⟩
  apply (mean S c _ sub _ _ (by linarith : -T≤T)).trans
  have coeffs : (∑ n ∈ S, ‖c n‖^2/(n:ℝ)^2) ≤ (3*X*(R-1)+2)/X^2 := by
    calc
      _ ≤ ∑ n ∈ S, if n∈E then 1/X^2 else 0 := Finset.sum_le_sum fun n h => by
        by_cases he : n∈E
        · rw [ite_eq_left he]; apply div_le_div₀ zero_le_one _ (by positivity) (pow_le_pow_left₀ xp.le (range h).1 2)
          exact (pow_le_pow_left₀ (norm_nonneg _) (rect_coeff_diff X lo hi hhi B f hf _ _ n (Finset.mem_Icc.mp (sub h)).1) 2).trans_eq (one_pow _)
        · simp [he,c,endpoint_coeff_support X lo hi R xp r1 hhi B f Y scale h he]
      _ ≤ (E.card:ℝ)*(1/X^2) := by
        rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]; gcongr
        exact fun n h => (Finset.mem_filter.mp h).2
      _ ≤ _ := (mul_le_mul_of_nonneg_right (endWindows_card xp r1) (by positivity : 0≤1/X^2)).trans_eq (by ring)
  have front : T-(-T)+K*(⌊2*X*R⌋₊:ℝ) ≤ 2*T+4*K*X := by
    have xmax := mul_le_mul_of_nonneg_left r2 (by positivity : 0≤2*X)
    linarith [mul_le_mul_of_nonneg_left ((Nat.floor_le (by positivity)).trans xmax) kp.le]
  apply (mul_le_mul front coeffs (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).trans
  have er : 0≤R-1 := by linarith
  have a : 2*T+4*K*X ≤ 4*(K+1)*(X+T) := by nlinarith only [mul_nonneg kp.le tp,xp.le,tp]
  have b : 3*X*(R-1)+2≤3*(X*(R-1)+1) := by ring_nf; linarith
  calc
    _ ≤ (4*(K+1)*(X+T))*(3*(X*(R-1)+1)/X^2) := mul_le_mul a (div_le_div_of_nonneg_right b (sq_nonneg _)) (by positivity) (by positivity)
    _ = _ := by field_simp; ring
end MR2016

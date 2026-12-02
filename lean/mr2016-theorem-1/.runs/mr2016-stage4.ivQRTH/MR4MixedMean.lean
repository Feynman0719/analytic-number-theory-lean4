import MR4Convolution

noncomputable section
set_option autoImplicit false
open Finset Complex MeasureTheory
namespace MR2016

lemma dirBlock_continuous (S : Finset ℕ) (a : ℕ → ℂ) (hp : ∀ n ∈ S, 0<n) :
    Continuous (dirBlock S a) := by
  apply continuous_finsetSum; intro n hn
  have ne : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (hp n hn).ne'
  simp only [Complex.cpow_def_of_ne_zero ne,div_eq_mul_inv,←Complex.exp_neg]; fun_prop

lemma dirBlock_mean : ∃ C : ℝ, 0<C ∧ ∀ (S : Finset ℕ) (a : ℕ → ℂ) (K : ℕ),
    S ⊆ Finset.Icc 1 K → ∀ H V : ℝ, H≤V →
    (∫ t in H..V, ‖dirBlock S a t‖^2) ≤
    (V-H+C*K)*∑ n ∈ S, ‖a n‖^2/(n:ℝ)^2 := by
  classical
  obtain ⟨C,cpos,h⟩ := Ingham.polynomial_mean
  refine ⟨C,cpos,?_⟩
  intro S a K sub H V hv
  by_cases kp : 0<K
  · let c := fun n : ℕ => if n∈S then a n/(n:ℂ) else 0
    have e (t : ℝ) : dirBlock S a t=Ingham.polynomial K c t := by
      unfold dirBlock Ingham.polynomial
      rw [←Finset.sum_subset sub (f := fun n => c n*Ingham.wave n (↑t*I)) (fun n _ hi => by simp [c,hi])]
      refine Finset.sum_congr rfl fun n hn => ?_
      have ne : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr (show 0<n from (Finset.mem_Icc.mp (sub hn)).1).ne'
      rw [Complex.cpow_add _ _ ne,Complex.cpow_one,Complex.cpow_def_of_ne_zero ne,←Complex.natCast_log]
      simp only [c,hn,ite_true,Ingham.wave,div_eq_mul_inv,mul_inv_rev,←Complex.exp_neg,neg_mul]; ring
    simp_rw [e]
    have b := h K kp c H V hv
    rw [←Finset.sum_subset sub (f := fun n => ‖c n‖^2) (fun n _ hi => by simp [c,hi])] at b
    have eq : (∑ n ∈ S, ‖c n‖^2) = ∑ n ∈ S, ‖a n‖^2/(n:ℝ)^2 := Finset.sum_congr rfl fun n hn => by simp [c,hn,div_pow]
    rwa [eq] at b
  · have k0 : K=0 := by omega
    have empty : S=∅ := Finset.subset_empty.mp (by simpa [k0] using sub)
    simp [empty,dirBlock]

/-- Retain the exact length ratio before rounding the power. -/
theorem mixed_mean_exact : ∃ C : ℝ, 0<C ∧ ∀ (X Y Z T : ℝ) (k : ℕ), 0<X → 1≤Y → 0<Z →
    0≤T → Z≤Y^k → ∀ (P B : Finset ℕ) (c a : ℕ → ℂ),
    (∀ p ∈ P, p.Prime ∧ Y≤(p:ℝ) ∧ (p:ℝ)≤2*Y) →
    (∀ m ∈ B, X/Z≤(m:ℝ) ∧ (m:ℝ)≤2*X/Z) →
    (∀ p ∈ P, ‖c p‖≤1) → (∀ m ∈ B, ‖a m‖≤1) →
    (∫ t in (-T)..T, ‖dirBlock P c t^k*dirBlock B a t‖^2) ≤
      C*(T/X+(2:ℝ)^k*(Y^k/Z))*(k.factorial:ℝ)^2 := by
  classical
  obtain ⟨C,cp,mean⟩ := dirBlock_mean
  let E := Real.exp 16
  refine ⟨4*E*(C+1),by dsimp [E]; positivity,?_⟩
  intro X Y Z T k xp y1 zp tp kl P B c a hp hb hc ha
  let S := (words P B k).image wordIndex
  let b := mixedCoeff P B k c a
  let M := 2*(2:ℝ)^k*(Y^k/Z)*X
  have yp : 0<Y := by linarith
  have supp {n : ℕ} (hn : n∈S) : X≤(n:ℝ) ∧ (n:ℝ)≤M := by
    obtain ⟨⟨u,m⟩,hu,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨h1,h2⟩ := Finset.mem_product.mp hu
    have pr := Fintype.mem_piFinset.mp h1
    have low : Y^k ≤ ∏ i, (u i:ℝ) := by
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin k => Y) (g := fun i => (u i:ℝ)) (fun _ _ => yp.le) (fun i _ => (hp _ (pr i)).2.1)
    have up : (∏ i, (u i:ℝ))≤(2*Y)^k := by
      simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => (u i:ℝ)) (g := fun _ : Fin k => 2*Y) (fun _ _ => by positivity) (fun i _ => (hp _ (pr i)).2.2)
    change X≤((∏ i, u i)*m:ℕ) ∧ (((∏ i, u i)*m:ℕ):ℝ)≤M
    push_cast
    constructor
    · calc
        _ = Z*(X/Z) := by field_simp
        _ ≤ _ := mul_le_mul (kl.trans low) (hb m h2).1 (by positivity) (by positivity)
    · apply (mul_le_mul up (hb m h2).2 (by positivity) (by positivity)).trans
      rw [mul_pow]
      dsimp [M]; apply le_of_eq; ring
  have subset : S ⊆ Finset.Icc 1 ⌊M⌋₊ := by
    intro n hn; exact Finset.mem_Icc.mpr ⟨Nat.cast_pos.mp (xp.trans_le (supp hn).1),Nat.le_floor (supp hn).2⟩
  have mass : ∑ n ∈ S, ‖b n‖^2/(n:ℝ)^2 ≤ (k.factorial:ℝ)^2*((2/X)*E) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (dyadic_divisor_tail y1 xp P S hp (fun n hn => (supp hn).1)) (sq_nonneg _))
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun n _ => ?_
    have e := pow_le_pow_left₀ (norm_nonneg _) (mixed_coeff_bound P B k c a (fun p h => (hp p h).1) hc ha n) 2
    rw [mul_pow,←pow_mul,Nat.mul_comm _ 2,pow_mul] at e
    norm_num at e
    exact (div_le_div_of_nonneg_right e (sq_nonneg _)).trans_eq (by ring)
  have m0 : 0≤M := by dsimp [M]; positivity
  have factor : T-(-T)+C*(⌊M⌋₊:ℝ) ≤ 2*T+C*M := by linarith [mul_le_mul_of_nonneg_left (Nat.floor_le m0) cp.le]
  simp_rw [mixed_expansion]
  apply (mean S b _ subset _ _ (by linarith)).trans
  apply (mul_le_mul factor mass (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).trans
  dsimp [M]; have ep : 0<E := Real.exp_pos _
  rw [show (2*T+C*(2*2^k*(Y^k/Z)*X))*((k.factorial:ℝ)^2*(2/X*E)) =
    4*E*(T/X+C*((2:ℝ)^k*(Y^k/Z)))*(k.factorial:ℝ)^2 by field_simp; ring]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [mul_assoc (4*E) (C+1)]; apply mul_le_mul_of_nonneg_left _ (by positivity)
  nlinarith only [mul_nonneg cp.le (div_nonneg tp xp.le),show 0≤(2:ℝ)^k*(Y^k/Z) by positivity]

/-- Mixed moment with the scale comparison exposed. This form also permits any prime sub-block. -/
theorem mixed_mean_block : ∃ C : ℝ, 0<C ∧ ∀ (X Y Z T : ℝ) (k : ℕ), 0<X → 1≤Y → 0<Z →
    0≤T → Z≤Y^k → Y^k≤Y*Z → ∀ (P B : Finset ℕ) (c a : ℕ → ℂ),
    (∀ p ∈ P, p.Prime ∧ Y≤(p:ℝ) ∧ (p:ℝ)≤2*Y) →
    (∀ m ∈ B, X/Z≤(m:ℝ) ∧ (m:ℝ)≤2*X/Z) →
    (∀ p ∈ P, ‖c p‖≤1) → (∀ m ∈ B, ‖a m‖≤1) →
    (∫ t in (-T)..T, ‖dirBlock P c t^k*dirBlock B a t‖^2) ≤
      C*(T/X+(2:ℝ)^k*Y)*(k.factorial:ℝ)^2 := by
  obtain ⟨C,cp,h⟩ := mixed_mean_exact
  refine ⟨C,cp,?_⟩
  intro X Y Z T k xp y1 zp tp kl ku P B c a hp hb hc ha
  apply (h X Y Z T k xp y1 zp tp kl P B c a hp hb hc ha).trans
  have div := (div_le_iff₀ zp).mpr ku
  gcongr

def dyadicNaturals (u : ℝ) := Finset.Icc ⌈u⌉₊ ⌊2*u⌋₊

def dyadicPrimes (u : ℝ) := (dyadicNaturals u).filter Nat.Prime

lemma mem_dyadic (y : ℝ) (hy : 0≤y) (n : ℕ) :
    n∈dyadicNaturals y ↔ y≤(n:ℝ) ∧ (n:ℝ)≤2*y := by
  simp only [dyadicNaturals,Finset.mem_Icc,Nat.ceil_le,Nat.le_floor_iff (by positivity : 0≤2*y)]

/-- MR 2016, §6 Lemma 13, on the domain of its logarithmic quotient. -/
theorem section_six_lemma_thirteen : ∃ C : ℝ, 0<C ∧ ∀ X Y₁ Y₂ T : ℝ,
    0<X → 1<Y₁ → 1≤Y₂ → 0≤T → ∀ c a : ℕ → ℂ, (∀ p ∈ dyadicPrimes Y₁, ‖c p‖≤1) →
    (∀ m ∈ dyadicNaturals (X/Y₂), ‖a m‖≤1) →
    let k := ⌈Real.log Y₂/Real.log Y₁⌉₊
    (∫ t in (-T)..T, ‖dirBlock (dyadicPrimes Y₁) c t^k*dirBlock (dyadicNaturals (X/Y₂)) a t‖^2) ≤
      C*(T/X+(2:ℝ)^k*Y₁)*((k+1).factorial:ℝ)^2 := by
  obtain ⟨C,cp,H⟩ := mixed_mean_block
  refine ⟨C,cp,?_⟩
  intro X Y Z T xp hy hz ht c a hc ha
  have yp : 0<Y := zero_lt_one.trans hy
  have zp : 0<Z := zero_lt_one.trans_le hz
  let k := ⌈Real.log Z/Real.log Y⌉₊
  have lp := Real.log_pos hy
  have lo := (div_le_iff₀ lp).mp (Nat.le_ceil (Real.log Z/Real.log Y))
  have hi := Nat.ceil_lt_add_one (div_nonneg (Real.log_nonneg hz) lp.le)
  have lower : Z≤Y^k := (Real.log_le_log_iff zp (pow_pos yp _)).mp (by rw [Real.log_pow]; exact lo)
  have upper : Y^k≤Y*Z := (Real.log_le_log_iff (pow_pos yp _) (mul_pos yp zp)).mp (by
    rw [Real.log_pow,Real.log_mul yp.ne' zp.ne']; have z := (mul_lt_mul_of_pos_right hi lp)
    rw [add_mul,div_mul_cancel₀ _ lp.ne'] at z; linarith)
  have est := H X Y Z T k xp hy.le zp ht lower upper (dyadicPrimes Y) (dyadicNaturals (X/Z)) c a
    (fun p hp => ⟨(Finset.mem_filter.mp hp).2,(mem_dyadic Y yp.le p).mp (Finset.mem_filter.mp hp).1⟩)
    (fun m hm => by simpa only [mul_div_assoc] using (mem_dyadic _ (div_nonneg xp.le zp.le) m).mp hm) hc ha
  apply est.trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_succ k)) 2) (by positivity)
end MR2016

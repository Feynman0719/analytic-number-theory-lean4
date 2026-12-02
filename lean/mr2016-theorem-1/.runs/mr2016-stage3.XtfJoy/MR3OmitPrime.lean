import MR3EulerCalculus

noncomputable section
set_option autoImplicit false
open Complex Set
namespace MR2016

def omitPrime (p : ℕ) (f : ℕ → ℝ) (n : ℕ) := if p∣n then 0 else f n

lemma omit_mult {p : ℕ} (hp : p.Prime) {f : ℕ → ℝ} (hm : RealMultiplicative f) : RealMultiplicative (omitPrime p f) := by
  refine ⟨by simp [omitPrime,hp.not_dvd_one,hm.1],?_⟩
  intro m n h
  by_cases h1 : p∣m <;> by_cases h2 : p∣n <;> simp [omitPrime,hp.dvd_mul,h1,h2,hm.2 m n h]

lemma omit_bound (p : ℕ) {f : ℕ → ℝ} (hf : ∀ n, |f n|≤1) (n : ℕ) : |omitPrime p f n|≤1 := by
  unfold omitPrime; split_ifs <;> simp [hf]

lemma omit_distance {p : ℕ} (hp : p.Prime) {f : ℕ → ℝ} (hf : ∀ n, |f n|≤1) (X y : ℝ) :
    primeDistance X f y-1 ≤ primeDistance X (omitPrime p f) y := by
  let P := primesAt X
  let F := fun (g : ℕ → ℝ) (q : ℕ) => (q:ℝ)⁻¹*(1-g q*Real.cos (y*Real.log q))
  have e {q : ℕ} (hq : q∈P) (hn : q≠p) : F f q-F (omitPrime p f) q=0 := by
    have hprime := (Finset.mem_filter.mp hq).2.1
    have h : ¬p∣q := by intro h; exact hn ((Nat.prime_dvd_prime_iff_eq hp hprime).mp h).symm
    simp [F,omitPrime,h]
  change (∑ q ∈ P, F f q)-1 ≤ ∑ q ∈ P, F (omitPrime p f) q
  rw [sub_le_comm,←Finset.sum_sub_distrib]
  by_cases h : p∈P
  · rw [Finset.sum_eq_single_of_mem p h (fun q hq hn => e hq hn)]
    have np : 1≤(p:ℝ) := by exact_mod_cast hp.pos
    have w : (p:ℝ)⁻¹≤1 := by simpa using inv_anti₀ zero_lt_one np
    have cs := Real.abs_cos_le_one (y*Real.log p)
    have a := mul_le_mul (hf p) cs (abs_nonneg _) zero_le_one
    rw [←abs_mul,one_mul] at a
    simp only [F,omitPrime,dvd_refl,ite_true,zero_mul,sub_zero,mul_one]
    nlinarith [mul_le_mul_of_nonneg_left (abs_le.mp a).1 (show 0≤(p:ℝ)⁻¹ by positivity)]
  · rw [Finset.sum_eq_zero (fun q hq => e hq (by rintro rfl; exact h hq))]; norm_num

lemma omit_min_distance {p : ℕ} (hp : p.Prime) {f : ℕ → ℝ} (hf : ∀ n, |f n|≤1) (X t T : ℝ) (ht : 0≤T) :
    minDistance X f t T-1 ≤ minDistance X (omitPrime p f) t T := by
  obtain ⟨v,hv,eq⟩ := minDistance_attained X (omitPrime p f) t T ht
  rw [eq]
  have b := minDistance_le (X := X) (v := t+v) (t := t) (T := T) hf (by simpa only [add_sub_cancel_left] using (abs_le.mpr hv))
  linarith [omit_distance hp hf X (t+v)]

theorem erase_product (X a y : ℝ) (ha : 0≤a) (f : ℕ → ℝ) (hm : RealMultiplicative f) (hf : ∀ n, |f n|≤1)
    {p : ℕ} (hp : p∈primesAt X) :
    (∏ q ∈ (primesAt X).erase p, localE (fun k => f (q^k)) (primeWave a y q)) =
      dampedSeries (smoothCoeff X (omitPrime p f)) (fun n => Real.log n) a y := by
  have pp := (Finset.mem_filter.mp hp).2.1
  rw [shifted_product X a y ha _ (omit_mult pp hm) (omit_bound _ hf),
    ←Finset.prod_erase_mul (primesAt X) _ hp]
  have self : localE (fun k => omitPrime p f (p^k)) (primeWave a y p)=1 := by
    rw [localE,tsum_eq_single 0]
    · simp [omitPrime,pp.not_dvd_one,hm.1]
    · intro k hk
      have dvd : p∣p^k := dvd_pow_self _ hk
      simp [omitPrime,dvd]
  rw [self,mul_one]
  apply Finset.prod_congr rfl; intro q hq
  apply tsum_congr; intro k
  have hq' := Finset.mem_erase.mp hq
  have qp := (Finset.mem_filter.mp hq'.2).2.1
  have h : ¬p∣q^k := fun d => hq'.1 ((Nat.prime_dvd_prime_iff_eq pp qp).mp (pp.dvd_of_dvd_pow d)).symm
  simp [omitPrime,h]
end MR2016

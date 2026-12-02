import MR3Euler
import MR3Weighted
import MR3Horizontal
import Mathlib.NumberTheory.EulerProduct.Basic

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Complex
namespace MR2016

def primesAt (X : ℝ) := primes (cutoff (Real.log X)) 0 (Real.log X)

def smoothCoeff (X : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℂ :=
  (Nat.factoredNumbers (primesAt X)).indicator (fun m : ℕ => ((f m:ℝ):ℂ)/(m:ℂ)) n

private def twistCoeff (f : ℕ → ℝ) (t : ℝ) (n : ℕ) : ℂ :=
  (f n:ℂ)*(phase (-t) n/(n:ℂ))

private lemma twist_mult (f : ℕ → ℝ) (hm : RealMultiplicative f) (t : ℝ) {m n : ℕ} (h : m.Coprime n) :
    twistCoeff f t (m*n)=twistCoeff f t m*twistCoeff f t n := by
  rcases eq_or_ne m 0 with rfl|hn
  · simp [twistCoeff]
  rcases eq_or_ne n 0 with rfl|hn'
  · simp [twistCoeff]
  simp only [twistCoeff,hm.2 m n h,phase,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr hn) (Nat.cast_ne_zero.mpr hn'),
    Complex.ofReal_mul,Complex.ofReal_add,mul_add,Complex.exp_add]
  ring

private lemma twist_power (f : ℕ → ℝ) (t : ℝ) (p k : ℕ) :
    twistCoeff f t (p^k)=(f (p^k):ℂ)*(phase (-t) p/(p:ℂ))^k := by
  simp only [twistCoeff,phase,Nat.cast_pow,Real.log_pow,Complex.ofReal_mul,Complex.ofReal_natCast,div_pow]
  rw [←Complex.exp_nat_mul]
  congr 3; ring

set_option maxHeartbeats 1200000 in
lemma smooth_boundary (X : ℝ) (f : ℕ → ℝ) (hm : RealMultiplicative f) (hf : ∀ n, |f n|≤1) (t : ℝ) :
    Summable (fun n => ‖smoothCoeff X f n‖) ∧
    boundarySeries (smoothCoeff X f) (fun n => Real.log n) t=eulerAtOne X t f := by
  let P := primesAt X
  let a := twistCoeff f t
  have one : a 1=1 := by simp [a,twistCoeff,phase,hm.1]
  have geom {p : ℕ} (hp : p.Prime) : Summable fun k => ‖a (p^k)‖ := by
    have rg : (p:ℝ)⁻¹<1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_geometric_of_lt_one (by positivity) rg)
    intro k
    rw [show a (p^k)=_ from twist_power f t p k,norm_mul,norm_pow,norm_div,phase_norm]
    simp only [Complex.norm_natCast,one_div]
    simpa using mul_le_mul_of_nonneg_right (hf (p^k)) (show 0≤((p:ℝ)⁻¹)^k by positivity)
  obtain ⟨s,h⟩ := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum one (fun hp => twist_mult f hm t hp) geom P
  have an (m : ℕ) : ‖a m‖=‖((f m:ℝ):ℂ)/(m:ℂ)‖ := by simp [a,twistCoeff,phase_norm,div_eq_mul_inv]
  have sums : Summable fun n => ‖smoothCoeff X f n‖ := by
    have ss : Summable (fun m : Nat.factoredNumbers P => ‖((f m:ℝ):ℂ)/(m:ℂ)‖) := by simpa only [an] using s
    apply (summable_subtype_iff_indicator (s := Nat.factoredNumbers P) (f := fun n : ℕ => ‖((f n:ℝ):ℂ)/(n:ℂ)‖)).mp ss |>.congr
    intro n
    by_cases hn : n∈Nat.factoredNumbers P
    · change _ = ‖(Nat.factoredNumbers P).indicator _ n‖; rw [indicator_of_mem hn,indicator_of_mem hn]
    · change _ = ‖(Nat.factoredNumbers P).indicator _ n‖; rw [indicator_of_notMem hn,indicator_of_notMem hn,norm_zero]
  refine ⟨sums,?_⟩
  have ident (n : ℕ) : smoothCoeff X f n*Complex.exp ((-(t*Real.log n):ℝ)*I) =
      (Nat.factoredNumbers P).indicator a n := by
    by_cases hn : n∈Nat.factoredNumbers P
    · simp only [smoothCoeff,P] at hn ⊢
      rw [indicator_of_mem hn,indicator_of_mem hn]
      unfold a twistCoeff phase
      simp only [Complex.ofReal_neg,Complex.ofReal_mul]
      rw [show -(↑t*↑(Real.log n))*I=I*(-(t:ℂ))*↑(Real.log n) by ring]; ring
    · change (Nat.factoredNumbers P).indicator _ n * _ = _
      simp [hn]
  rw [boundarySeries]
  simp_rw [ident]
  rw [←tsum_subtype,h.tsum_eq]
  have pp : P.filter Nat.Prime=P := Finset.filter_true_of_mem fun _ h => (Finset.mem_filter.mp h).2.1
  rw [pp]
  apply Finset.prod_congr rfl
  intro p hp
  have sa := (geom ((Finset.mem_filter.mp hp).2.1)).of_norm
  rw [←sa.sum_add_tsum_nat_add 2]
  simp [Finset.sum_range_succ,twist_power,primeEuler,a,hm.1,phase,add_assoc]
end MR2016

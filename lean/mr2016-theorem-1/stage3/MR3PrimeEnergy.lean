import MR3MellinMean

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex
namespace MR2016

private lemma lambda_mass (S : Finset ℕ) (x : ℝ) (hx : ∀ n ∈ S, Real.log n≤x) :
    ∑ n ∈ S, ArithmeticFunction.vonMangoldt n≤cheb*Real.exp x := by
  have sub : S ⊆ Finset.Icc 0 ⌊Real.exp x⌋₊ := by
    intro n hn
    refine Finset.mem_Icc.mpr ⟨by omega,Nat.le_floor ?_⟩
    rcases eq_or_ne n 0 with rfl|hnz
    · simp [Real.exp_nonneg]
    · rw [←Real.exp_log (by positivity : 0<(n:ℝ)),Real.exp_le_exp]
      exact hx n hn
  exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => ArithmeticFunction.vonMangoldt_nonneg (n := i))).trans
    ((Chebyshev.psi_eq_sum_Icc _).symm.le.trans (Chebyshev.psi_le_const_mul_self (Real.exp_pos x).le))

private lemma nat_log_nonneg (n : ℕ) : 0≤Real.log n := by
  cases n with
  | zero => simp
  | succ n => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos n

def dampedCoeff (S : Finset ℕ) (d : ℕ → ℂ) (a : ℝ) (n : ℕ) : ℂ :=
  if n∈S then d n * (Real.exp (-(1+a)*Real.log n):ℝ) else 0

private lemma causal_prime_bound (S : Finset ℕ) (d : ℕ → ℂ) (hd : ∀ n ∈ S, ‖d n‖≤ArithmeticFunction.vonMangoldt n)
    (a : ℝ) (ha : 0<a) (ha' : a≤1) (x : ℝ) (hx : 0≤x) :
    ‖∑' n, dampedCoeff S d a n*((if Real.log n<x then Real.exp (Real.log n-x) else 0 : ℝ):ℂ)‖ ≤
      2*cheb*Real.exp (-a*x/2) := by
  let P := S.filter fun n : ℕ => Real.log n<x
  rw [tsum_eq_sum (s := P) (fun n hn => by
    by_cases hs : n∈S
    · have nc : ¬Real.log n<x := fun o => hn (Finset.mem_filter.mpr ⟨hs,o⟩); simp [dampedCoeff,nc]
    · simp [dampedCoeff,hs])]
  apply (norm_sum_le ..).trans
  have normterm (n : ℕ) (hn : n∈P) :
      ‖dampedCoeff S d a n*((if Real.log n<x then Real.exp (Real.log n-x) else 0 : ℝ):ℂ)‖ =
      ‖d n‖*Real.exp (-x-a*Real.log n) := by
    obtain ⟨hs,hj⟩ := Finset.mem_filter.mp hn
    simp only [dampedCoeff,hs,ite_true,hj,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    rw [mul_assoc,←Real.exp_add]; congr 2; ring
  rw [Finset.sum_congr rfl normterm]
  let small := P.filter fun n : ℕ => Real.log n≤x/2
  let large := P.filter fun n : ℕ => ¬Real.log n≤x/2
  have split := Finset.sum_filter_add_sum_filter_not P (fun n : ℕ => Real.log n≤x/2)
    (fun n => ‖d n‖*Real.exp (-x-a*Real.log n))
  rw [←split]
  have bnd (U : Finset ℕ) (us : U ⊆ S) (j v : ℝ) (hu : ∀ n ∈ U, Real.log n≤j)
      (he : ∀ n ∈ U, -x-a*Real.log n≤v) :
      (∑ n ∈ U, ‖d n‖*Real.exp (-x-a*Real.log n)) ≤ cheb*Real.exp (j+v) := by
    calc
      _ ≤ ∑ n ∈ U, ArithmeticFunction.vonMangoldt n * Real.exp v := Finset.sum_le_sum fun n h =>
        mul_le_mul (hd n (us h)) (Real.exp_le_exp.mpr (he n h)) (Real.exp_pos _).le ArithmeticFunction.vonMangoldt_nonneg
      _ = _ := (Finset.sum_mul ..).symm
      _ ≤ (cheb*Real.exp j)*Real.exp v := mul_le_mul_of_nonneg_right (lambda_mass U j hu) (Real.exp_pos _).le
      _ = _ := by rw [Real.exp_add,mul_assoc]
  have left := bnd small (fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1) (x/2) (-x)
    (fun _ h => (Finset.mem_filter.mp h).2) (fun n _ => by linarith [mul_nonneg ha.le (nat_log_nonneg n)])
  have right := bnd large (fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1) x (-x-a*x/2)
    (fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2.le)
    (fun n h => by have l := lt_of_not_ge (Finset.mem_filter.mp h).2; nlinarith [mul_nonneg ha.le (sub_nonneg.mpr l.le)])
  have ex : Real.exp (x/2+-x) ≤ Real.exp (-a*x/2) := Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right ha' hx])
  rw [show x+(-x-a*x/2) = -a*x/2 by ring] at right
  linarith [mul_le_mul_of_nonneg_left ex cheb_pos.le]

/-- The small-frequency prime factor in the logarithmic derivative. This is uniform over every
finite truncation and arbitrary complex phases, including prime powers. -/
theorem mangoldt_cauchy_energy (S : Finset ℕ) (d : ℕ → ℂ)
    (hd : ∀ n ∈ S, ‖d n‖≤ArithmeticFunction.vonMangoldt n) (a : ℝ) (ha : 0<a) (ha' : a≤1) :
    (∫ y : ℝ, ‖boundarySeries (dampedCoeff S d a) (fun n => Real.log n) y‖^2*cauchyWeight y)
      ≤ 8*cheb^2/a := by
  have sb : Summable fun n => ‖dampedCoeff S d a n‖ := summable_of_ne_finset_zero (s := S) fun n hn => by simp [dampedCoeff,hn]
  rw [←mellin_prefix_energy _ _ sb]
  let q := fun x : ℝ => ‖∑' n, dampedCoeff S d a n*((if Real.log n<x then Real.exp (Real.log n-x) else 0 : ℝ):ℂ)‖^2
  let g := (Ioi (0:ℝ)).indicator (fun x => (2*cheb)^2*Real.exp ((-a)*x))
  have gi : Integrable g := by
    rw [show g = _ from rfl,integrable_indicator_iff measurableSet_Ioi]
    exact (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul _
  have bd (x : ℝ) : q x≤g x := by
    by_cases h : 0<x
    · unfold g; rw [indicator_of_mem (show x∈Ioi (0:ℝ) from h)]
      have pos := causal_prime_bound S d hd a ha ha' x h.le
      apply (pow_le_pow_left₀ (norm_nonneg _) pos 2).trans_eq
      rw [mul_pow,pow_two (Real.exp _),←Real.exp_add]; congr 2; ring
    · have nn (n : ℕ) : ¬Real.log n<x := not_lt.mpr ((le_of_not_gt h).trans (nat_log_nonneg n))
      simp [q,g,nn,h]
  have bdint : (∫ x, q x) ≤ ∫ x, g x := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _) gi (.of_forall bd)
  change 2*(∫ x, q x)≤_
  apply (mul_le_mul_of_nonneg_left bdint (by norm_num : (0:ℝ)≤2)).trans_eq
  dsimp [g]
  rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
  simp; ring
end MR2016

import MR3FrequencyTail
import MR3EulerShift
import Mathlib.Analysis.SumIntegralComparisons

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory Complex
namespace MR2016

lemma reciprocal_power_sum {a : ℝ} (ha : 0<a) :
    (∑' n : ℕ, (n:ℝ)^(-1-a))≤1+1/a := by
  let s := -1-a
  have hs : s< -1 := by dsimp [s]; linarith
  have hsum := Real.summable_nat_rpow.mpr hs
  have anti : AntitoneOn (fun x : ℝ => x^s) (Ici ((1:ℕ):ℝ)) := fun x hx _ _ hv =>
    Real.rpow_le_rpow_of_nonpos (by exact zero_lt_one.trans_le hx) hv (by linarith)
  have est := AntitoneOn.tsum_comp_add_le_integral 1 anti (integrableOn_Ioi_rpow_of_lt hs (by norm_num))
    (fun x hx => Real.rpow_nonneg (by have : (1:ℝ)<x := hx; linarith) _)
  simp only [Nat.cast_one,integral_Ioi_rpow_of_lt hs zero_lt_one,Real.one_rpow] at est
  change (∑' n : ℕ, (n:ℝ)^s)≤_
  rw [←hsum.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,Real.zero_rpow (show s≠0 by linarith),
    zero_add,Nat.cast_one,Real.one_rpow]
  have e : -1/(s+1)=1/a := by dsimp [s]; ring_nf
  rw [e] at est
  exact add_le_add le_rfl est

private lemma log_dom {n : ℕ} (hn : 0<n) {a : ℝ} (ha : 0<a) :
    Real.log n ≤ (2/a)*(n:ℝ)^(a/2) := by
  have p : 0<(n:ℝ) := Nat.cast_pos.mpr hn
  rw [Real.rpow_def_of_pos p,div_mul_eq_mul_div,le_div_iff₀ ha]
  linarith [Real.add_one_le_exp (Real.log n*(a/2))]

/-- Uniform derivative coefficient bound after the smooth-number cutoff or any other restriction. -/
theorem derivative_coefficients {b : ℕ → ℂ} {a T : ℝ} (ha : 0<a) (hu : a≤1) (ht : 0<T) (bz : b 0=0)
    (hb : ∀ n : ℕ, 0<n → ‖b n‖≤Real.log n*(n:ℝ)^(-1-a)) :
    Summable (fun n => ‖b n‖) ∧ Summable (fun n : ℕ => (T+n)*‖b n‖^2) ∧
    (∑' n : ℕ, (T+n)*‖b n‖^2) ≤ 192*T+8/a^3 := by
  let g := fun n : ℕ => 64*T*(n:ℝ)^(-(3/2):ℝ) + (4/a^2)*(n:ℝ)^(-1-a)
  have sh : Summable g := ((Real.summable_nat_rpow.mpr (by norm_num : -(3/2:ℝ)< -1)).mul_left _).add
    ((Real.summable_nat_rpow.mpr (by linarith : -1-a< -1)).mul_left _)
  have bh (c : ℝ) (hc : 0<c) (n : ℕ) (hn : 0<n) :
      ‖b n‖≤(2/c)*(n:ℝ)^(c/2+(-1-a)) := by
    rw [Real.rpow_add (Nat.cast_pos.mpr hn)]
    calc
      _ ≤ _ := hb n hn
      _ ≤ ((2/c)*(n:ℝ)^(c/2))*(n:ℝ)^(-1-a) :=
        mul_le_mul_of_nonneg_right (log_dom hn hc) (Real.rpow_nonneg (by positivity) _)
      _ = _ := by ring
  have bs (n : ℕ) (hn : 0<n) (c : ℝ) (hc : 0<c) :
      ‖b n‖^2≤(2/c)^2*(n:ℝ)^(c+(-2-2*a)) := by
    have v := pow_le_pow_left₀ (norm_nonneg _) (bh c hc n hn) 2
    rw [mul_pow,←Real.rpow_mul_natCast (by positivity : 0≤(n:ℝ))] at v
    convert v using 3; push_cast; ring
  have point (n : ℕ) : (T+n)*‖b n‖^2≤g n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · simp [bz,g]; positivity
    have np : 0<(n:ℝ) := Nat.cast_pos.mpr hn
    have no : 1≤(n:ℝ) := by exact_mod_cast hn
    have small := bs n hn (1/2) (by norm_num)
    have large := bs n hn a ha
    have a1 : ‖b n‖^2 ≤ 64*(n:ℝ)^(-(3/2):ℝ) := by
      apply small.trans
      apply mul_le_mul (by norm_num) (Real.rpow_le_rpow_of_exponent_le no (by linarith)) (by positivity) (by norm_num)
    have a2 : (n:ℝ)*‖b n‖^2≤ (4/a^2)*(n:ℝ)^(-1-a) := by
      apply (mul_le_mul_of_nonneg_left large np.le).trans_eq
      rw [show -1-a=1+(a+(-2-2*a)) by ring,Real.rpow_add np 1 (a+(-2-2*a)),Real.rpow_one]; ring
    dsimp [g]; nlinarith [mul_le_mul_of_nonneg_left a1 ht.le]
  have ab : Summable (fun n => ‖b n‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ ((Real.summable_nat_rpow.mpr (by linarith : a/2+(-1-a)< -1)).mul_left (2/a))
    intro n
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · rw [bz,norm_zero]; positivity
    · exact bh a ha n hn
  have su := Summable.of_nonneg_of_le (fun n : ℕ => mul_nonneg (show 0≤T+n by positivity) (sq_nonneg ‖b n‖)) point sh
  refine ⟨ab,su,(su.tsum_le_tsum point sh).trans ?_⟩
  rw [show (∑' n, g n)=64*T*(∑' n : ℕ, (n:ℝ)^(-(3/2):ℝ))+(4/a^2)*(∑' n : ℕ, (n:ℝ)^(-1-a)) by
    unfold g; rw [Summable.tsum_add ((Real.summable_nat_rpow.mpr (by norm_num)).mul_left _)
      ((Real.summable_nat_rpow.mpr (by linarith)).mul_left _),tsum_mul_left,tsum_mul_left]]
  have e := reciprocal_power_sum (by norm_num : (0:ℝ)<1/2)
  norm_num at e
  have b1 := mul_le_mul_of_nonneg_left e (show 0≤64*T by positivity)
  have b2 := mul_le_mul_of_nonneg_left (reciprocal_power_sum ha) (show 0≤4/a^2 by positivity)
  have last : (4/a^2)*(1+1/a)≤8/a^3 := by field_simp; linarith
  linarith

end MR2016

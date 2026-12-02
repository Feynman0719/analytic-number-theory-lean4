import SharpMean
noncomputable section
set_option autoImplicit false
open Complex ArithmeticFunction Finset Filter MeasureTheory
open scoped LSeries.notation Topology
namespace Fourth
def tau (n : ℕ) : ℝ := n.divisors.card
def coef (n : ℕ) : ℂ := tau n
private theorem conv_one : (1 : ℕ → ℂ) ⍟ 1 = coef := by
  funext n
  simp [LSeries.convolution_def,coef,tau,← Nat.map_div_right_divisors]
theorem tau_series {s : ℂ} (hs : 1<s.re) : LSeriesHasSum coef s (riemannZeta s ^2) := by
  rw [← conv_one,pow_two]
  exact (LSeriesHasSum_one hs).convolution (LSeriesHasSum_one hs)

private theorem tau_submul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  unfold tau
  exact_mod_cast (show (a*b).divisors.card ≤ a.divisors.card*b.divisors.card by
    rw [Nat.divisors_mul]; exact Finset.card_mul_le)

private theorem four_coeff (n : ℕ) :
    (tau n)^2 ≤ ((coef ⍟ coef) n).re := by
  simp only [LSeries.convolution_def,Complex.re_sum]
  calc
    _ = ∑ _p ∈ n.divisorsAntidiagonal, tau n := by simp [tau,pow_two,← Nat.map_div_right_divisors]
    _ ≤ _ := sum_le_sum fun p hp => by
      have eq := (Nat.mem_divisorsAntidiagonal.mp hp).1
      simpa only [coef,← Complex.ofReal_mul,Complex.ofReal_re,eq] using tau_submul p.1 p.2

/-- A truncated Rankin bound for every finite support, with no cutoff loss. -/
theorem mass {u : ℝ} (hu : 1<u) (S : Finset ℕ) :
    (∑ n ∈ S,(tau n)^2*(n:ℝ)^(-u)) ≤ (1+1/(u-1))^4 := by
  let b := coef ⍟ coef
  have H := (tau_series (s := (u:ℂ)) hu).convolution (tau_series (s := (u:ℂ)) hu)
  have H' := Complex.hasSum_re H
  have eq (n : ℕ) : (LSeries.term b (u:ℂ) n).re = (b n).re*(n:ℝ)^(-u) := by
    by_cases hn : n=0
    · subst n; simp [b,LSeries.convolution_def]
    · rw [LSeries.term_of_ne_zero hn, ← Complex.ofReal_natCast,← Complex.ofReal_cpow (by positivity),
        Complex.div_ofReal_re,Real.rpow_neg (by positivity),div_eq_mul_inv]
  have pos (n : ℕ) : 0 ≤ (LSeries.term b (u:ℂ) n).re := by
    rw [eq]; exact mul_nonneg ((sq_nonneg _).trans (four_coeff _)) (by positivity)
  have z := LSeriesHasSum_one (s := (u:ℂ)) hu
  have zval : (riemannZeta (u:ℂ)) = ((∑' n : ℕ,(n:ℝ)^(-u)):ℝ) := by
    rw [← z.tsum_eq, Complex.ofReal_tsum]
    apply tsum_congr; intro n
    by_cases hn : n=0
    · subst n; simp [Real.zero_rpow (by linarith : -u≠0)]
    · simp [LSeries.term_of_ne_zero hn,Real.rpow_neg (Nat.cast_nonneg n),Complex.ofReal_cpow (Nat.cast_nonneg n),one_div]
  calc
    _ ≤ ∑ n ∈ S,(LSeries.term b (u:ℂ) n).re := sum_le_sum fun n _ => by
      rw [eq]; exact mul_le_mul_of_nonneg_right (four_coeff _) (by positivity)
    _ ≤ _ := (H'.summable.sum_le_tsum _ (fun n _ => pos n)).trans_eq H'.tsum_eq
    _ ≤ _ := by
      rw [zval,← pow_two,← pow_mul]
      norm_num only [Complex.ofReal_pow,← Complex.ofReal_pow,Complex.ofReal_re]
      exact pow_le_pow_left₀ (tsum_nonneg fun n => by positivity) (Ingham.tsum_rpow_neg_le hu) _

#print axioms conv_one
#print axioms tau_submul
#print axioms four_coeff
end Fourth

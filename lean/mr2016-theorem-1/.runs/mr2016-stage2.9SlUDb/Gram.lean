import Gaussian

noncomputable section
set_option autoImplicit false
open Complex Finset
open scoped ComplexConjugate
namespace MR2016

def amp (b : ℝ) (n : ℕ) : ℝ :=
  ArithmeticFunction.vonMangoldt n * Real.exp (-(b-Real.log n)^2/4)
def phase (t : ℝ) (n : ℕ) : ℂ := Complex.exp (I*t*(Real.log n))
lemma amp_nonneg (b : ℝ) (n : ℕ) : 0 ≤ amp b n :=
  mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.exp_pos _).le
lemma phase_mul_conj (t v : ℝ) (n : ℕ) : phase t n * conj (phase v n) = phase (t-v) n := by
  simp only [phase, ← Complex.exp_conj, map_mul, Complex.conj_I,Complex.conj_ofReal, ← Complex.exp_add]
  push_cast
  congr 1; ring
lemma atom_eq (b u : ℝ) (n : ℕ) :
    (amp b n : ℂ)*phase u n = coeff n*weight b u n := by
  unfold amp phase coeff weight
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  apply congrArg (_ * ·)
  apply congrArg Complex.exp
  ring
def dual (S : Finset ℝ) (c : ℝ → ℂ) (n : ℕ) := ∑ t ∈ S, c t*phase t n

/-- The arithmetic Gram kernel is the full Gaussian Mangoldt sum at the
difference of the two frequencies. -/
theorem gram_expansion (b : ℝ) (S : Finset ℝ) (c : ℝ → ℂ) :
    HasSum (fun n => amp b n * ‖dual S c n‖^2)
      ((∑ t ∈ S, ∑ v ∈ S, (c t*conj (c v))*smoothSum b (t-v)).re) := by
  have pair (t v : ℝ) : HasSum (fun n => (c t*conj (c v))*(coeff n*weight b (t-v) n))
      ((c t*conj (c v))*smoothSum b (t-v)) := (smooth_summable b (t-v)).hasSum.mul_left _
  have H := hasSum_sum (s := S) (fun t _ => hasSum_sum (s := S) (fun v _ => pair t v))
  have eqn (n : ℕ) : (∑ t ∈ S, ∑ v ∈ S, (c t*conj (c v))*(coeff n*weight b (t-v) n)) =
      (amp b n : ℂ)*(dual S c n*conj (dual S c n)) := by
    simp only [dual,map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    apply Finset.sum_congr rfl
    intro v _
    rw [← atom_eq,← phase_mul_conj]
    ring
  simp only [eqn,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_mul] at H
  simpa only [Complex.ofReal_re] using Complex.hasSum_re H

/-- Positivity replaces a prime-supported finite block by the full
Mangoldt Gram form. -/
theorem prime_gram (b : ℝ) (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime)
    (S : Finset ℝ) (c : ℝ → ℂ) :
    ∑ p ∈ P, (Real.log p * Real.exp (-(b-Real.log p)^2/4)) * ‖dual S c p‖^2 ≤
      ∑ t ∈ S, ∑ v ∈ S, ‖c t‖*‖c v‖*‖smoothSum b (t-v)‖ := by
  have h := gram_expansion b S c
  calc
    _ = ∑ n ∈ P, amp b n*‖dual S c n‖^2 := by
      apply Finset.sum_congr rfl
      intro p hp'; simp only [amp,ArithmeticFunction.vonMangoldt_apply_prime (hp p hp')]
    _ ≤ _ := (h.summable.sum_le_tsum P (fun i _ => mul_nonneg (amp_nonneg _ _) (sq_nonneg _))).trans_eq h.tsum_eq
    _ ≤ ‖∑ t ∈ S, ∑ v ∈ S, (c t*conj (c v))*smoothSum b (t-v)‖ := Complex.re_le_norm _
    _ ≤ _ := (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ =>
      (norm_sum_le _ _).trans_eq (by simp only [norm_mul,Complex.norm_conj]))

end MR2016

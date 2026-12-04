import Ramare
import FiniteMean
import Mathlib.Analysis.PSeries
import Mathlib.Data.Nat.Factorization.Basic

set_option autoImplicit false

namespace MR2016

open Finset

private def squareSupport (P : Finset ℕ) (N : ℕ) : Finset ℕ :=
  P.biUnion fun p => (range (N+1)).filter fun n => n ≠ 0 ∧ p*p ∣ n

private theorem support_card (P : Finset ℕ) (N k Q : ℕ) (hblock : P ⊆ Ioo k Q) :
    ((squareSupport P N).card : ℝ) ≤ N * (2 / ((k : ℝ) + 1)) := by
  calc
    _ ≤ ((∑ p ∈ P, N / (p*p) : ℕ) : ℝ) := by
      exact_mod_cast (card_biUnion_le.trans (Finset.sum_le_sum fun p _ =>
        (Nat.card_multiples' N (p*p)).le))
    _ ≤ ∑ p ∈ P, (N : ℝ) * ((p : ℝ)^2)⁻¹ := by
      push_cast
      apply sum_le_sum
      intro p _
      simpa only [Nat.cast_mul, pow_two, div_eq_mul_inv] using
        (Nat.cast_div_le (m := N) (n := p*p) (α := ℝ))
    _ = N * ∑ p ∈ P, ((p : ℝ)^2)⁻¹ := (mul_sum ..).symm
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (sum_le_sum_of_subset_of_nonneg hblock (fun _ _ _ => by positivity)).trans
        (sum_Ioo_inv_sq_le k Q)

noncomputable def errorCoeff (P : Finset ℕ) (a b c : ℕ → ℂ) (X n : ℕ) : ℂ :=
  if X ≤ n then squareRemainder P a b c n / (n : ℂ) else 0

/-- Integrated contribution of repeated block primes to the dyadic
Dirichlet polynomial at real part one. k+1 is the lower block endpoint. -/
theorem ramare_square_mean :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset ℕ) (k Q X : ℕ), 0 < X → P ⊆ Ioo k Q →
      (∀ p ∈ P, Nat.Prime p) → ∀ a b c : ℕ → ℂ,
      (∀ n, ‖a n‖ ≤ 1) → (∀ m, ‖b m‖ ≤ 1) → (∀ p ∈ P, ‖c p‖ ≤ 1) →
      ∀ H V : ℝ, H ≤ V →
        (∫ t in H..V, ‖Ingham.polynomial (2*X) (errorCoeff P a b c X) t‖^2) ≤
          (V-H+C*(2*X)) * (16 / ((X : ℝ) * (k+1))) := by
  obtain ⟨C, hC, mean⟩ := Ingham.polynomial_mean
  refine ⟨C, hC, ?_⟩
  intro P k Q X hX hblock hP a b c ha hb hc H V hHV
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hfac : 0 ≤ V-H+C*(2*X) := add_nonneg (sub_nonneg.mpr hHV) (by positivity)
  have hm := mean (2*X) (by omega) (errorCoeff P a b c X) H V hHV
  push_cast at hm
  apply hm.trans
  apply mul_le_mul_of_nonneg_left _ hfac
  let D := squareSupport P (2*X)
  let S := Icc 1 (2*X)
  have hz (n : ℕ) (hn : n ∈ S) (hnD : n ∉ D) : errorCoeff P a b c X n = 0 := by
    have hr := squareRemainder_eq_zero P a b c n (by
      intro p hp hd
      apply hnD
      exact mem_biUnion.mpr ⟨p, hp, mem_filter.mpr
        ⟨mem_range.mpr (by have := (mem_Icc.mp hn).2; omega),
          by have := (mem_Icc.mp hn).1; omega, hd⟩⟩)
    simp [errorCoeff, hr]
  have hcoef (n : ℕ) : ‖errorCoeff P a b c X n‖ ≤ 2 / X := by
    by_cases hn : X ≤ n
    · rw [errorCoeff, ite_eq_left hn, norm_div, Complex.norm_natCast]
      exact div_le_div₀ (by norm_num) (norm_squareRemainder_le P hP a b c ha hb hc n)
        hx (by exact_mod_cast hn)
    · simp only [errorCoeff, ite_eq_right hn, norm_zero]
      positivity
  calc
    _ ≤ ∑ n ∈ S, if n ∈ D then (2 / (X : ℝ))^2 else 0 := by
      apply sum_le_sum
      intro n hn
      split_ifs with h
      · exact pow_le_pow_left₀ (norm_nonneg _) (hcoef n) 2
      · simp [hz n hn h]
    _ ≤ (D.card : ℝ) * (2 / X)^2 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      gcongr
      exact fun _ hm => (mem_filter.mp hm).2
    _ ≤ _ := by
      have h := support_card P (2*X) k Q hblock
      push_cast at h
      calc
        _ ≤ (2*(X : ℝ)*(2/((k : ℝ)+1))) * (2/X)^2 :=
          mul_le_mul_of_nonneg_right h (sq_nonneg _)
        _ = _ := by field_simp; ring

#print axioms ramare_square_mean

end MR2016

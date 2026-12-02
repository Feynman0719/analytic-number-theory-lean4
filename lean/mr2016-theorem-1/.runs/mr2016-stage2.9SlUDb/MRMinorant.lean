import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace MR2016

/-- A two-harmonic minorant with mean 19/64 for real coefficients. -/
theorem real_twist_minorant (v u : ℝ) (hv : |v| ≤ 1) :
    19/64 - (5/16) * Real.cos (2*u) + (1/64) * Real.cos (4*u) ≤
      1 - v * Real.cos u := by
  have hprod : v * Real.cos u ≤ |Real.cos u| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      simpa using mul_le_mul_of_nonneg_right hv (abs_nonneg (Real.cos u)))
  have hnonneg := mul_nonneg (pow_nonneg (sub_nonneg.mpr (Real.abs_cos_le_one u)) 3)
    (show 0 ≤ 3 + |Real.cos u| by positivity)
  rw [show 4*u = 2*(2*u) by ring]
  simp only [Real.cos_two_mul]
  apply le_trans _ (sub_le_sub_left hprod 1)
  rcases le_total 0 (Real.cos u) with hp | hn
  · rw [abs_of_nonneg hp] at *
    nlinarith only [hnonneg]
  · rw [abs_of_nonpos hn] at *
    nlinarith only [hnonneg]

/-- Finite reciprocal-weight distance bound on the selected prime block.
The inequality works for any finite set of natural indices. -/
theorem distance_block (S : Finset ℕ) (f phase : ℕ → ℝ)
    (hf : ∀ p ∈ S, |f p| ≤ 1) :
    (19/64 : ℝ) * (∑ p ∈ S, (p : ℝ)⁻¹)
      - (5/16 : ℝ) * (∑ p ∈ S, (p : ℝ)⁻¹ * Real.cos (2 * phase p))
      + (1/64 : ℝ) * (∑ p ∈ S, (p : ℝ)⁻¹ * Real.cos (4 * phase p))
      ≤ ∑ p ∈ S, (p : ℝ)⁻¹ * (1 - f p * Real.cos (phase p)) := by
  calc
    _ = ∑ p ∈ S, (p : ℝ)⁻¹ *
        (19/64 - (5/16) * Real.cos (2 * phase p) + (1/64) * Real.cos (4 * phase p)) := by
      simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro p _
      ring
    _ ≤ _ := Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
      (real_twist_minorant _ _ (hf p hp)) (by positivity)

#print axioms distance_block

end MR2016

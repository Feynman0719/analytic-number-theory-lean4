/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Mathlib
noncomputable section
open Set Filter MeasureTheory
namespace Ingham
lemma tsum_rpow_neg_le {σ : ℝ} (hσ : 1 < σ) :
    ∑' n : ℕ, (n : ℝ) ^ (-σ) ≤ 1 + 1 / (σ - 1) := by
  have hσ1 : (0 : ℝ) < σ - 1 := by linarith
  have hsum : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) :=
    Real.summable_nat_rpow.mpr (by linarith)
  -- the shifted tail is bounded by the integral `1/(σ−1)`
  have htail : ∑' i : ℕ, ((i + 2 : ℕ) : ℝ) ^ (-σ) ≤ 1 / (σ - 1) := by
    apply Real.tsum_le_of_sum_range_le (fun i => Real.rpow_nonneg (by positivity) _)
    intro N
    -- antitone integral comparison on `[1, 1+N]`
    have hanti : AntitoneOn (fun t : ℝ => t ^ (-σ)) (Icc (1 : ℝ) (1 + (N : ℝ))) := by
      intro a ha b _ hab
      exact Real.rpow_le_rpow_of_nonpos (by simp only [mem_Icc] at ha; linarith [ha.1]) hab
        (by linarith)
    have hsi := AntitoneOn.sum_le_integral (x₀ := (1 : ℝ)) (a := N)
      (f := fun t : ℝ => t ^ (-σ)) hanti
    have hlhs : ∑ i ∈ Finset.range N, ((i + 2 : ℕ) : ℝ) ^ (-σ)
        = ∑ i ∈ Finset.range N, (fun t : ℝ => t ^ (-σ)) ((1 : ℝ) + ↑(i + 1)) := by
      apply Finset.sum_congr rfl; intro i _; congr 1; push_cast; ring
    have h1le : (1 : ℝ) ≤ 1 + (N : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    have h0notmem : (0 : ℝ) ∉ Set.uIcc (1 : ℝ) (1 + (N : ℝ)) := by
      rw [Set.uIcc_of_le h1le]; intro hmem; linarith [hmem.1]
    have hint : ∫ t in (1 : ℝ)..(1 + (N : ℝ)), t ^ (-σ) ≤ 1 / (σ - 1) := by
      rw [integral_rpow (Or.inr ⟨by linarith, h0notmem⟩), Real.one_rpow,
        show ((-σ) + 1) = -(σ - 1) by ring]
      set u : ℝ := (1 + (N : ℝ)) ^ (-(σ - 1)) with hu
      have hupos : (0 : ℝ) ≤ u := Real.rpow_nonneg (by positivity) _
      have hule : u ≤ 1 := by
        rw [hu]; exact Real.rpow_le_one_of_one_le_of_nonpos h1le (by linarith)
      have e1 : (u - 1) / (-(σ - 1)) = (1 - u) * (σ - 1)⁻¹ := by
        rw [div_neg, ← neg_div, neg_sub, div_eq_mul_inv]
      rw [e1]
      calc (1 - u) * (σ - 1)⁻¹ ≤ 1 * (σ - 1)⁻¹ :=
            mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (by linarith))
        _ = 1 / (σ - 1) := by rw [one_mul, one_div]
    calc ∑ i ∈ Finset.range N, ((i + 2 : ℕ) : ℝ) ^ (-σ)
        = ∑ i ∈ Finset.range N, (fun t : ℝ => t ^ (-σ)) ((1 : ℝ) + ↑(i + 1)) := hlhs
      _ ≤ ∫ t in (1 : ℝ)..(1 + (N : ℝ)), t ^ (-σ) := hsi
      _ ≤ 1 / (σ - 1) := hint
  -- reassemble `∑' n = (n=0) + (n=1) + tail`
  have hsplit := hsum.sum_add_tsum_nat_add 2
  have h0 : ((0 : ℕ) : ℝ) ^ (-σ) = 0 := by
    rw [Nat.cast_zero, Real.zero_rpow (by linarith)]
  have h1 : ((1 : ℕ) : ℝ) ^ (-σ) = 1 := by rw [Nat.cast_one, Real.one_rpow]
  rw [← hsplit]
  have hrange : ∑ i ∈ Finset.range 2, ((i : ℕ) : ℝ) ^ (-σ) = 1 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one, h0, h1]; ring
  rw [hrange]
  linarith [htail]

end Ingham

/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Mathlib
open MeasureTheory Complex Set ArithmeticFunction Filter
open scoped LSeries.notation ArithmeticFunction.Moebius Topology BigOperators
namespace Salt.SW
lemma LSeries_moebius_eq_zeta_inv {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗μ s = (riemannZeta s)⁻¹ := by
  have hz : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs
  have h1 : riemannZeta s * LSeries ↗μ s = 1 := by
    rw [← LSeries_one_eq_riemannZeta hs]; exact LSeries_one_mul_Lseries_moebius hs
  field_simp
  linear_combination h1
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

/-- **The c-line bound.** For `σ > 1` and any `t`, `‖(ζ(σ+it))⁻¹‖ ≤ 1 + 1/(σ−1)`, via the
Dirichlet series `1/ζ = ∑ μ(n) n^{−s}` majorized by `∑ n^{−σ} ≤ 1 + 1/(σ−1)`. -/
lemma norm_zeta_inv_cline_le {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    ‖(riemannZeta ((σ : ℂ) + (t : ℂ) * I))⁻¹‖ ≤ 1 + 1 / (σ - 1) := by
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I with hsdef
  have hre : s.re = σ := by rw [hsdef]; simp
  have hs : 1 < s.re := by rw [hre]; exact hσ
  rw [← LSeries_moebius_eq_zeta_inv hs]
  have hsummable : Summable (fun n : ℕ => ‖LSeries.term ↗μ s n‖) :=
    summable_norm_iff.mpr (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hcomp : Summable (fun n : ℕ => (n : ℝ) ^ (-σ)) := Real.summable_nat_rpow.mpr (by linarith)
  have hterm : ∀ n : ℕ, ‖LSeries.term ↗μ s n‖ ≤ (n : ℝ) ^ (-σ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [LSeries.norm_term_eq, ite_eq_left rfl]
      exact Real.rpow_nonneg (Nat.cast_nonneg 0) _
    · rw [LSeries.norm_term_eq, ite_eq_right hn, hre, Real.rpow_neg (Nat.cast_nonneg n)]
      have hμ : ‖(↗μ : ℕ → ℂ) n‖ ≤ 1 := by
        have hcast : (↗μ : ℕ → ℂ) n = (((ArithmeticFunction.moebius n : ℤ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_eq_abs, ← Int.cast_abs]
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one
      have hpow : (0 : ℝ) < (n : ℝ) ^ σ :=
        Real.rpow_pos_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hn) σ
      rw [div_le_iff₀ hpow, inv_mul_cancel₀ hpow.ne']
      exact hμ
  calc ‖LSeries ↗μ s‖
      ≤ ∑' n : ℕ, ‖LSeries.term ↗μ s n‖ := norm_tsum_le_tsum_norm hsummable
    _ ≤ ∑' n : ℕ, (n : ℝ) ^ (-σ) := hsummable.tsum_le_tsum hterm hcomp
    _ ≤ 1 + 1 / (σ - 1) := tsum_rpow_neg_le hσ
end Salt.SW

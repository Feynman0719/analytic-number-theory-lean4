/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import PoleEstimate
import EulerPositive
import RetainedZero
open Complex DirichletCharacter Filter Metric
open scoped LSeries.notation Topology
namespace ShortPrimes.ClassicalRegion
theorem zeta_zero_free_strip :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ {ρ : ℂ}, riemannZeta ρ = 0 → |ρ.im| ≤ 1 → ρ.re ≤ 1 - ε₀ := by
  -- the zero set is closed and nonempty (trivial zero at `-2`)
  have hZne : riemannZetaZeros.Nonempty := by
    refine ⟨-2, ?_⟩
    rw [mem_riemannZetaZeros]
    have h := riemannZeta_neg_two_mul_nat_add_one 0
    simpa using h
  -- the compact Re = 1 segment
  set L₀ : Set ℂ := (fun t : ℝ => (1 : ℂ) + (t : ℂ) * I) '' Set.Icc (-1 : ℝ) 1 with hL₀
  have hL₀compact : IsCompact L₀ :=
    isCompact_Icc.image (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have hL₀ne : L₀.Nonempty := (Set.nonempty_Icc.mpr (by norm_num)).image _
  -- positive `infDist` at every segment point (`Re = 1 ⇒ ζ ≠ 0`)
  have hpos : ∀ x ∈ L₀, 0 < infDist x riemannZetaZeros := by
    intro x hx
    obtain ⟨t, _, rfl⟩ := hx
    have hxre : ((1 : ℂ) + (t : ℂ) * I).re = 1 := by simp
    have hne : (1 : ℂ) + (t : ℂ) * I ∉ riemannZetaZeros := by
      rw [mem_riemannZetaZeros]
      exact riemannZeta_ne_zero_of_one_le_re (le_of_eq hxre.symm)
    exact (isClosed_riemannZetaZeros.notMem_iff_infDist_pos hZne).mp hne
  -- the minimum over the compact segment
  obtain ⟨x₀, hx₀L, hx₀min⟩ := hL₀compact.exists_isMinOn hL₀ne
    (continuous_infDist_pt (s := riemannZetaZeros)).continuousOn
  refine ⟨infDist x₀ riemannZetaZeros, hpos x₀ hx₀L, ?_⟩
  intro ρ hρ0 hγ
  have hρZ : ρ ∈ riemannZetaZeros := mem_riemannZetaZeros.mpr hρ0
  have hxL : (1 : ℂ) + (ρ.im : ℂ) * I ∈ L₀ := ⟨ρ.im, Set.mem_Icc.mpr (abs_le.mp hγ), rfl⟩
  have hmin : infDist x₀ riemannZetaZeros ≤ infDist ((1 : ℂ) + (ρ.im : ℂ) * I) riemannZetaZeros :=
    isMinOn_iff.mp hx₀min _ hxL
  have hle : infDist ((1 : ℂ) + (ρ.im : ℂ) * I) riemannZetaZeros
      ≤ dist ((1 : ℂ) + (ρ.im : ℂ) * I) ρ := infDist_le_dist_of_mem hρZ
  have hρre : ρ.re < 1 := by
    by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ0
  have hdist : dist ((1 : ℂ) + (ρ.im : ℂ) * I) ρ = 1 - ρ.re := by
    rw [Complex.dist_eq]
    have hsub : ((1 : ℂ) + (ρ.im : ℂ) * I) - ρ = ((1 - ρ.re : ℝ) : ℂ) := by
      apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - ρ.re)]
  rw [hdist] at hle
  linarith [hmin, hle]

/-! ## 5. The quantitative ζ zero-free region -/

set_option maxHeartbeats 800000 in
-- The 3-4-1 assembly rewrites the heavy `LFunction`/`LSeries` log-derivatives at three points and
-- runs the Davenport chain in one declaration; it needs more than the default budget.
/-- **S3f — the quantitative ζ zero-free region (de la Vallée Poussin).** There is an explicit
constant `c₃ > 0` such that every zero `ρ` of `ζ` with `Re ρ ≥ 1/2` satisfies
`Re ρ ≤ 1 − c₃ / log(|Im ρ| + 2)`. Here `c₃ = min(1/75712, ε₀·log 2)`, `ε₀` the fixed-strip
constant. -/
theorem zeta_zero_free_region :
    ∃ c₃ : ℝ, 0 < c₃ ∧ ∀ {ρ : ℂ}, riemannZeta ρ = 0 → 1 / 2 ≤ ρ.re →
      ρ.re ≤ 1 - c₃ / Real.log (|ρ.im| + 2) := by
  obtain ⟨ε₀, hε₀pos, hstrip⟩ := zeta_zero_free_strip
  refine ⟨min (1 / 75712) (ε₀ * Real.log 2),
    lt_min (by norm_num) (mul_pos hε₀pos (Real.log_pos (by norm_num))), ?_⟩
  intro ρ hzero hre
  set c₃ : ℝ := min (1 / 75712) (ε₀ * Real.log 2) with hc₃
  set Lv : ℝ := Real.log (|ρ.im| + 2) with hLdef
  have hLlog2 : Real.log 2 ≤ Lv := by
    rw [hLdef]; exact Real.log_le_log (by norm_num) (by linarith [abs_nonneg ρ.im])
  have hLpos : 0 < Lv := lt_of_lt_of_le (Real.log_pos (by norm_num)) hLlog2
  have hβ1 : ρ.re < 1 := by
    by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hzero
  rcases le_or_gt 1 |ρ.im| with hγ1 | hγ1
  · -- Case `|γ| ≥ 1`: the 3-4-1 keep-one region
    have hL1 : (1 : ℝ) ≤ Lv := by
      rw [hLdef]
      have hexp : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h3 : (1 : ℝ) ≤ Real.log 3 := (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
      exact le_trans h3 (Real.log_le_log (by norm_num) (by linarith [hγ1]))
    rcases le_or_gt ρ.re (1 / 2) with hβ | hβ
    · -- `Re ρ ≤ 1/2`: trivial (`c₃/Lv ≤ 1/2`)
      have hc₃Lv : c₃ / Lv ≤ 1 / 2 := by
        have hc1 : c₃ ≤ 1 / 75712 := min_le_left _ _
        rw [div_le_iff₀ hLpos]; nlinarith [hL1, hc1]
      linarith [hβ, hc₃Lv]
    · -- `1/2 < Re ρ`: the Davenport extraction
      set dd : ℝ := 1 / 10816 with hdddef
      have hddpos : (0 : ℝ) < dd := by norm_num
      have hddlt1 : dd < 1 := by rw [hdddef]; norm_num
      set σ : ℝ := 1 + dd / Lv with hσdef
      have hddL : dd / Lv ≤ dd := by rw [div_le_iff₀ hLpos]; nlinarith [hL1, hddpos]
      have hσ1 : 1 < σ := by
        rw [hσdef]; have : 0 < dd / Lv := div_pos hddpos hLpos; linarith
      have hσ2 : σ < 2 := by rw [hσdef]; linarith [hddL, hddlt1]
      -- the ζ 3-4-1 at the trivial character mod `1`
      have h341 := three_four_one_logDeriv (1 : DirichletCharacter ℂ 1) hσ1 ρ.im
      rw [show ((1 : DirichletCharacter ℂ 1) ^ 2) = 1 from one_pow 2] at h341
      set s1 : ℂ := (σ : ℂ) + (ρ.im : ℂ) * I with hs1def
      set s2 : ℂ := (σ : ℂ) + 2 * (ρ.im : ℂ) * I with hs2def
      have hσ0C : (1 : ℝ) < ((σ : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact hσ1
      have hσ1C : (1 : ℝ) < s1.re := by rw [hs1def]; simpa using hσ1
      have hσ2C : (1 : ℝ) < s2.re := by rw [hs2def]; simpa using hσ1
      rw [neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ 1) hσ0C,
          neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ 1) hσ1C,
          neg_logDeriv_LSeries_eq (1 : DirichletCharacter ℂ 1) hσ2C] at h341
      simp only [LFunction_modOne_eq] at h341
      -- A₀ : the sharp real-`σ` pole bound
      have hA0 : (-logDeriv riemannZeta (σ : ℂ)).re ≤ 1 / (σ - 1) + 1 := by
        rw [logDeriv_apply, ← neg_div]; exact neg_logDeriv_zeta_le hσ1 hσ2.le
      -- A₁ : the retained-zero bound at `s₁`
      have hA1 : (-logDeriv riemannZeta s1).re
          ≤ (1 / (s1 - 1)).re + 1080 * Real.log (|ρ.im| + 2) - 1 / (σ - ρ.re) := by
        have h := zeta_neg_re_logDeriv_le_keep hzero hβ hβ1 hσ1 hσ2
        rw [← hs1def] at h; exact h
      -- A₂ : the drop-all bound at `s₂`
      have hA2 : (-logDeriv riemannZeta s2).re
          ≤ (1 / (s2 - 1)).re + 1080 * Real.log (|ρ.im| + 2) := by
        have h := zeta_neg_re_logDeriv_le hσ1 hσ2.le (γ := ρ.im)
        rw [← hs2def] at h; exact h
      -- the pole real parts are `≤ 1` (heights `|γ| ≥ 1`, `|2γ| ≥ 2`)
      have hP1 : (1 / (s1 - 1)).re ≤ 1 := by
        have him : (s1 - 1).im = ρ.im := by
          rw [hs1def]; simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        have hn : (1 : ℝ) ≤ ‖s1 - 1‖ := by
          have h := Complex.abs_im_le_norm (s1 - 1); rw [him] at h; linarith [hγ1]
        calc (1 / (s1 - 1)).re ≤ ‖1 / (s1 - 1)‖ :=
              le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
          _ = 1 / ‖s1 - 1‖ := by rw [norm_div, norm_one]
          _ ≤ 1 := by rw [div_le_one (by linarith : (0 : ℝ) < ‖s1 - 1‖)]; exact hn
      have hP2 : (1 / (s2 - 1)).re ≤ 1 := by
        have him : (s2 - 1).im = 2 * ρ.im := by
          rw [hs2def]; simp [Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.I_re,
            Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        have hn : (1 : ℝ) ≤ ‖s2 - 1‖ := by
          have h := Complex.abs_im_le_norm (s2 - 1); rw [him] at h
          have h2 : (2 : ℝ) * |ρ.im| = |2 * ρ.im| := by rw [abs_mul]; norm_num
          nlinarith [hγ1, h, h2, abs_nonneg (2 * ρ.im)]
        calc (1 / (s2 - 1)).re ≤ ‖1 / (s2 - 1)‖ :=
              le_trans (le_abs_self _) (Complex.abs_re_le_norm _)
          _ = 1 / ‖s2 - 1‖ := by rw [norm_div, norm_one]
          _ ≤ 1 := by rw [div_le_one (by linarith : (0 : ℝ) < ‖s2 - 1‖)]; exact hn
      -- the Davenport chain `4/(σ−β) ≤ 3/(σ−1) + 5408 Lv`
      have e8 : (8 : ℝ) ≤ 8 * Lv := by nlinarith [hL1]
      have key : 4 * (1 / (σ - ρ.re)) ≤ 3 * (1 / (σ - 1)) + 5408 * Lv := by
        linarith [h341, hA0, hA1, hA2, hP1, hP2, e8, hLdef]
      have hchain' : 4 / (dd / Lv + (1 - ρ.re)) ≤ 3 / (dd / Lv) + 5408 * Lv := by
        rw [mul_one_div, mul_one_div] at key
        have e1 : σ - ρ.re = dd / Lv + (1 - ρ.re) := by rw [hσdef]; ring
        have e2 : σ - 1 = dd / Lv := by rw [hσdef]; ring
        rw [e1, e2] at key; exact key
      have hCdd : (5408 : ℝ) * dd = 1 / 2 := by rw [hdddef]; norm_num
      have hext := zero_free_extraction hLpos hddpos hCdd hβ1 hchain'
      have hfin : c₃ / Lv ≤ dd / (7 * Lv) := by
        rw [show dd / (7 * Lv) = dd / 7 / Lv from (div_div dd 7 Lv).symm,
            div_le_div_iff_of_pos_right hLpos]
        have hval : dd / 7 = 1 / 75712 := by rw [hdddef]; norm_num
        rw [hval]; exact min_le_left _ _
      linarith [hext, hfin]
  · -- Case `|γ| < 1`: the fixed zero-free strip
    have hst := hstrip hzero (le_of_lt hγ1)
    have hc₃le : c₃ ≤ ε₀ * Lv :=
      le_trans (min_le_right _ _) (mul_le_mul_of_nonneg_left hLlog2 hε₀pos.le)
    have hc₃Lv : c₃ / Lv ≤ ε₀ := by rw [div_le_iff₀ hLpos]; linarith [hc₃le]
    linarith [hst, hc₃Lv]


theorem classical_nonvanishing : ∃ c : ℝ, 0<c ∧ ∀ s : ℂ,
    1-c/Real.log (|s.im|+2) ≤ s.re → riemannZeta s≠0 := by
  obtain ⟨C,hC,Z⟩ := zeta_zero_free_region
  let c := min (C/2) (Real.log 2/4)
  have l2 := Real.log_pos (by norm_num : (1:ℝ)<2)
  refine ⟨c,lt_min (by positivity) (by positivity),?_⟩
  intro s h z
  have inc := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith [abs_nonneg s.im] : 2≤|s.im|+2)
  have lp := l2.trans_le inc
  have bd : c/Real.log (|s.im|+2)≤1/4 := (div_le_iff₀ lp).mpr (by dsimp [c]; linarith [min_le_right (C/2) (Real.log 2/4)])
  have iz := Z z (by linarith : 1/2 ≤ s.re)
  have strict : c/Real.log (|s.im|+2)<C/Real.log (|s.im|+2) := by
    apply div_lt_div_of_pos_right _ lp
    exact (min_le_left _ _).trans_lt (by linarith)
  linarith
end ShortPrimes.ClassicalRegion

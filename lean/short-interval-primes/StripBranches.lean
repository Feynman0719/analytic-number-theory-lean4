/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import PhasePrefixes
import ExpSumWindow
namespace Salt.ExpSum
open Real Finset
lemma sum_Icc_rpow_neg_le {σ : ℝ} (hσ : σ ≤ 1) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (1 - σ) * (1 + Real.log N) := by
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have h1σ : (0 : ℝ) ≤ 1 - σ := by linarith
  -- termwise: n^{-σ} ≤ N^{1-σ} · n⁻¹
  have hterm : ∀ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) ≤ (N : ℝ) ^ (1 - σ) * (n : ℝ)⁻¹ := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn1 : 1 ≤ n := hn.1
    have hnN : n ≤ N := hn.2
    have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    have hpow : (n : ℝ) ^ (1 - σ) ≤ (N : ℝ) ^ (1 - σ) :=
      Real.rpow_le_rpow (le_of_lt hnR) (by exact_mod_cast hnN) h1σ
    calc (n : ℝ) ^ (-σ) = (n : ℝ) ^ (1 - σ) * (n : ℝ) ^ (-1 : ℝ) := by
            rw [← Real.rpow_add hnR]; ring_nf
      _ = (n : ℝ) ^ (1 - σ) * (n : ℝ)⁻¹ := by rw [Real.rpow_neg_one]
      _ ≤ (N : ℝ) ^ (1 - σ) * (n : ℝ)⁻¹ :=
            mul_le_mul_of_nonneg_right hpow (by positivity)
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.mul_sum]
  have hharm : ∑ n ∈ Finset.Icc 1 N, (n : ℝ)⁻¹ ≤ 1 + Real.log N := by
    have h := harmonic_le_one_add_log N
    rw [harmonic_eq_sum_Icc, Rat.cast_sum] at h
    simp only [Rat.cast_inv, Rat.cast_natCast] at h
    exact h
  exact mul_le_mul_of_nonneg_left hharm (Real.rpow_nonneg (le_of_lt hNR) _)

/-! ## R3 — the collapsed prefix block (explicit constant 288) -/

/-- **The collapsed prefix block bound.**  On the honest van der Corput window
`λ ∈ [N^{−3+8/2^k}, N^{−1}]`, the two-term prefix bound collapses to the single
power `‖∑_{N<n≤x} n^{−it}‖ ≤ 288·N^{1−1/(2^k−2)}` (`288 = 144·2`; both terms are
`≤ N^{1−α}`, the `β`-arm identity `α(2^k−2) = 1` being exact). -/
theorem zeta_block_prefix_collapse (k : ℕ) (hk : 2 ≤ k)
    (t : ℝ) (N : ℕ) (lam : ℝ) (x : ℤ) (ht : 0 < t) (hkN : k ≤ N)
    (hlam : lam = t / (2 * π) * ((k - 1).factorial : ℝ) * (((2 * N + k : ℕ) : ℝ) ^ k)⁻¹)
    (hx1 : (N : ℤ) < x) (hx2 : x ≤ 2 * N)
    (hrlo : (N : ℝ) ^ (-3 + 8 / (2 : ℝ) ^ k) ≤ lam) (hrhi : lam ≤ (N : ℝ) ^ (-1 : ℝ)) :
    ‖∑ n ∈ Finset.Ioc (N : ℤ) x, eR (phi t n)‖
      ≤ 288 * (N : ℝ) ^ (1 - 1 / ((2 : ℝ) ^ k - 2)) := by
  have hb := zeta_block_vdC_prefix k hk t N lam x ht hkN hlam hx1 hx2
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have h2k : (4 : ℝ) ≤ (2 : ℝ) ^ k := four_le_two_pow k hk
  set p : ℝ := (2 : ℝ) ^ k with hp
  set α : ℝ := 1 / (p - 2) with hαdef
  set β : ℝ := 1 - 4 / p with hβdef
  have hppos : (0 : ℝ) < p := by rw [hp]; positivity
  have hp2ne : p - 2 ≠ 0 := ne_of_gt (by linarith [h2k])
  have hα0 : 0 < α := by rw [hαdef]; exact div_pos one_pos (by linarith [h2k])
  have hlampos : (0 : ℝ) < lam := lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) hrlo
  have hlamnn : (0 : ℝ) ≤ lam := le_of_lt hlampos
  have hterm1 : (N : ℝ) * lam ^ α ≤ (N : ℝ) ^ (1 - α) := by
    have h1 : lam ^ α ≤ (N : ℝ) ^ (-α) := by
      have hstep := Real.rpow_le_rpow hlamnn hrhi (le_of_lt hα0)
      rwa [← Real.rpow_mul (le_of_lt hNpos), show (-1 : ℝ) * α = -α from by ring] at hstep
    calc (N : ℝ) * lam ^ α ≤ (N : ℝ) * (N : ℝ) ^ (-α) :=
          mul_le_mul_of_nonneg_left h1 (le_of_lt hNpos)
      _ = (N : ℝ) ^ (1 - α) := by
          nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
          rw [← Real.rpow_add hNpos, show (1 : ℝ) + (-α) = 1 - α from by ring]
  have hterm2 : (N : ℝ) ^ β * lam ^ (-α) ≤ (N : ℝ) ^ (1 - α) := by
    set M : ℝ := (N : ℝ) ^ (-3 + 8 / p) with hM
    have hMpos : (0 : ℝ) < M := Real.rpow_pos_of_pos hNpos _
    have hlaminv : lam ^ (-α) ≤ M ^ (-α) := by
      rw [Real.rpow_neg hlamnn, Real.rpow_neg (le_of_lt hMpos)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hMpos _)
        (Real.rpow_le_rpow (le_of_lt hMpos) hrlo (le_of_lt hα0))
    have hstep : (N : ℝ) ^ β * lam ^ (-α) ≤ (N : ℝ) ^ β * M ^ (-α) :=
      mul_le_mul_of_nonneg_left hlaminv (Real.rpow_nonneg (le_of_lt hNpos) _)
    have hcombine : (N : ℝ) ^ β * M ^ (-α) = (N : ℝ) ^ (1 - α) := by
      rw [hM, ← Real.rpow_mul (le_of_lt hNpos), ← Real.rpow_add hNpos]
      congr 1
      rw [hβdef, hαdef]; field_simp; ring
    rw [← hcombine]; exact hstep
  refine le_trans hb ?_
  have hsum : (N : ℝ) * lam ^ α + (N : ℝ) ^ β * lam ^ (-α) ≤ 2 * (N : ℝ) ^ (1 - α) := by
    linarith [hterm1, hterm2]
  calc 144 * ((N : ℝ) * lam ^ α + (N : ℝ) ^ β * lam ^ (-α))
      ≤ 144 * (2 * (N : ℝ) ^ (1 - α)) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = 288 * (N : ℝ) ^ (1 - α) := by ring

/-! ## R4 — Stone A: the three window discharges (all with `x`-prefix) -/

/-- **R4a — the `k ≥ 4` window discharge.**  On the honest factorial-shifted
window `t ∈ [N^{k−2}/(k−2)!, N^{k−1}/(k−1)!]` with floor `N ≥ (k!)^6`, the prefix
block collapses to `288·N^{1−1/(2^k−2)}`.  Mirrors `zeta_block_window`'s
λ-sandwich, then applies `zeta_block_prefix_collapse`. -/
theorem zeta_window_prefix (k : ℕ) (hk : 4 ≤ k) (t : ℝ) (N : ℕ) (x : ℤ)
    (hN0 : (k.factorial : ℝ) ^ 6 ≤ (N : ℝ))
    (hlo : (N : ℝ) ^ ((k : ℝ) - 2) / ((k - 2).factorial : ℝ) ≤ t)
    (hhi : t ≤ (N : ℝ) ^ ((k : ℝ) - 1) / ((k - 1).factorial : ℝ))
    (hx1 : (N : ℤ) < x) (hx2 : x ≤ 2 * N) :
    ‖∑ n ∈ Finset.Ioc (N : ℤ) x, eR (phi t n)‖
      ≤ 288 * (N : ℝ) ^ (1 - 1 / ((2 : ℝ) ^ k - 2)) := by
  have hfac1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := le_trans (one_le_pow₀ hfac1) hN0
  have hNpos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le one_pos hN1
  have hkN : k ≤ N := by
    have h1 : (k : ℝ) ≤ (N : ℝ) :=
      calc (k : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial k
        _ ≤ (k.factorial : ℝ) ^ 6 := le_self_pow₀ hfac1 (by norm_num)
        _ ≤ (N : ℝ) := hN0
    exact_mod_cast h1
  have hπpos : (0 : ℝ) < π := Real.pi_pos
  have h2πpos : (0 : ℝ) < 2 * π := by positivity
  have hf1 : (1 : ℝ) ≤ ((k - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 1)
  have hf2 : (1 : ℝ) ≤ ((k - 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k - 2)
  have hf1pos : (0 : ℝ) < ((k - 1).factorial : ℝ) := lt_of_lt_of_le one_pos hf1
  have hf2pos : (0 : ℝ) < ((k - 2).factorial : ℝ) := lt_of_lt_of_le one_pos hf2
  have hbaseN : 0 < 2 * N + k := by omega
  have hbase_pos : (0 : ℝ) < ((2 * N + k : ℕ) : ℝ) := by exact_mod_cast hbaseN
  have hden_pos : (0 : ℝ) < ((2 * N + k : ℕ) : ℝ) ^ k := pow_pos hbase_pos k
  have hDne : (((2 * N + k : ℕ) : ℝ) ^ k) ≠ 0 := ne_of_gt hden_pos
  have htpos : 0 < t := by
    have hp : (0 : ℝ) < (N : ℝ) ^ ((k : ℝ) - 2) / ((k - 2).factorial : ℝ) :=
      div_pos (Real.rpow_pos_of_pos hNpos _) hf2pos
    linarith
  set lam : ℝ := t / (2 * π) * ((k - 1).factorial : ℝ) * (((2 * N + k : ℕ) : ℝ) ^ k)⁻¹
    with hlam_def
  have hlam_eq :
      lam * (2 * π * (((2 * N + k : ℕ) : ℝ) ^ k)) = t * ((k - 1).factorial : ℝ) := by
    rw [hlam_def]; field_simp
  have hbase_up : ((2 * N + k : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
    have h : 2 * N + k ≤ 3 * N := by omega
    calc ((2 * N + k : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by exact_mod_cast h
      _ = 3 * (N : ℝ) := by push_cast; ring
  have hbase_lo : 2 * (N : ℝ) ≤ ((2 * N + k : ℕ) : ℝ) := by
    have h : 2 * N ≤ 2 * N + k := by omega
    calc 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) := by push_cast; ring
      _ ≤ ((2 * N + k : ℕ) : ℝ) := by exact_mod_cast h
  have hden_up : ((2 * N + k : ℕ) : ℝ) ^ k ≤ (3 : ℝ) ^ k * (N : ℝ) ^ k := by
    calc ((2 * N + k : ℕ) : ℝ) ^ k ≤ (3 * (N : ℝ)) ^ k :=
          pow_le_pow_left₀ (le_of_lt hbase_pos) hbase_up k
      _ = (3 : ℝ) ^ k * (N : ℝ) ^ k := by rw [mul_pow]
  have hden_lo : (2 : ℝ) ^ k * (N : ℝ) ^ k ≤ ((2 * N + k : ℕ) : ℝ) ^ k := by
    calc (2 : ℝ) ^ k * (N : ℝ) ^ k = (2 * (N : ℝ)) ^ k := by rw [mul_pow]
      _ ≤ ((2 * N + k : ℕ) : ℝ) ^ k := pow_le_pow_left₀ (by positivity) hbase_lo k
  have hmargin : 2 * π * (3 : ℝ) ^ k ≤ (N : ℝ) ^ (1 - 8 / (2 : ℝ) ^ k) := by
    have hs1 : 2 * π * (3 : ℝ) ^ k ≤ 8 * (3 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right (by linarith [Real.pi_le_four]) (by positivity)
    have hs2 : (8 : ℝ) * (3 : ℝ) ^ k ≤ (k.factorial : ℝ) ^ 3 := by
      exact_mod_cast eight_mul_three_pow_le_factorial_cube k hk
    have hhalf : ((k.factorial : ℝ) ^ 6) ^ (1 / 2 : ℝ) = (k.factorial : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (k.factorial : ℝ) 6, ← Real.rpow_mul (by positivity),
          ← Real.rpow_natCast (k.factorial : ℝ) 3]
      norm_num
    have hs3 : (k.factorial : ℝ) ^ 3 ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← hhalf]; exact Real.rpow_le_rpow (by positivity) hN0 (by norm_num)
    have hs4 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 - 8 / (2 : ℝ) ^ k) := by
      apply Real.rpow_le_rpow_of_exponent_le hN1
      have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ k :=
        calc (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
          _ ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hk
      have h2kpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hbnd : 8 / (2 : ℝ) ^ k ≤ 1 / 2 := by
        rw [div_le_div_iff₀ h2kpos (by norm_num)]; linarith
      linarith
    linarith [hs1, hs2, hs3, hs4]
  have hnum : (N : ℝ) ^ ((k : ℝ) - 2) ≤ t * ((k - 1).factorial : ℝ) := by
    have e1 : (N : ℝ) ^ ((k : ℝ) - 2) ≤ t * ((k - 2).factorial : ℝ) :=
      (div_le_iff₀ hf2pos).mp hlo
    have hfle : ((k - 2).factorial : ℝ) ≤ ((k - 1).factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega : k - 2 ≤ k - 1)
    exact le_trans e1 (mul_le_mul_of_nonneg_left hfle (le_of_lt htpos))
  have hcore : (N : ℝ) ^ (-3 + 8 / (2 : ℝ) ^ k) * (2 * π * (((2 * N + k : ℕ) : ℝ) ^ k))
      ≤ t * ((k - 1).factorial : ℝ) := by
    have hA : (N : ℝ) ^ (-3 + 8 / (2 : ℝ) ^ k) * (2 * π * (((2 * N + k : ℕ) : ℝ) ^ k))
        ≤ (N : ℝ) ^ (-3 + 8 / (2 : ℝ) ^ k) * (2 * π * ((3 : ℝ) ^ k * (N : ℝ) ^ k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_up (le_of_lt h2πpos))
        (Real.rpow_nonneg (le_of_lt hNpos) _)
    have hB : (N : ℝ) ^ (-3 + 8 / (2 : ℝ) ^ k) * (2 * π * ((3 : ℝ) ^ k * (N : ℝ) ^ k))
        ≤ (N : ℝ) ^ ((k : ℝ) - 2) := by
      have heq1 : (N : ℝ) ^ (-3 + 8 / (2 : ℝ) ^ k) * (2 * π * ((3 : ℝ) ^ k * (N : ℝ) ^ k))
          = (2 * π * (3 : ℝ) ^ k) * (N : ℝ) ^ ((-3 + 8 / (2 : ℝ) ^ k) + (k : ℝ)) := by
        rw [← Real.rpow_natCast (N : ℝ) k,
            Real.rpow_add hNpos (-3 + 8 / (2 : ℝ) ^ k) (k : ℝ)]
        ring
      rw [heq1]
      have heq2 : (N : ℝ) ^ (1 - 8 / (2 : ℝ) ^ k)
            * (N : ℝ) ^ ((-3 + 8 / (2 : ℝ) ^ k) + (k : ℝ)) = (N : ℝ) ^ ((k : ℝ) - 2) := by
        rw [← Real.rpow_add hNpos]
        congr 1
        ring
      rw [← heq2]
      exact mul_le_mul_of_nonneg_right hmargin (Real.rpow_nonneg (le_of_lt hNpos) _)
    exact le_trans (le_trans hA hB) hnum
  have hrlo : (N : ℝ) ^ (-3 + 8 / (2 : ℝ) ^ k) ≤ lam := by
    rw [← hlam_eq] at hcore
    exact le_of_mul_le_mul_right hcore (mul_pos h2πpos hden_pos)
  have hnum_up : t * ((k - 1).factorial : ℝ) ≤ (N : ℝ) ^ ((k : ℝ) - 1) :=
    (le_div_iff₀ hf1pos).mp hhi
  have hconst1 : (1 : ℝ) ≤ 2 * π * (2 : ℝ) ^ k := by
    have h2π1 : (1 : ℝ) ≤ 2 * π := by linarith [Real.pi_gt_three]
    have h2k1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    calc (1 : ℝ) ≤ 2 * π := h2π1
      _ ≤ 2 * π * (2 : ℝ) ^ k := le_mul_of_one_le_right (le_of_lt h2πpos) h2k1
  have hcore_up : t * ((k - 1).factorial : ℝ)
      ≤ (N : ℝ) ^ (-1 : ℝ) * (2 * π * (((2 * N + k : ℕ) : ℝ) ^ k)) := by
    have hA' : (N : ℝ) ^ ((k : ℝ) - 1)
        ≤ (N : ℝ) ^ (-1 : ℝ) * (2 * π * ((2 : ℝ) ^ k * (N : ℝ) ^ k)) := by
      have heq : (N : ℝ) ^ (-1 : ℝ) * (2 * π * ((2 : ℝ) ^ k * (N : ℝ) ^ k))
          = (2 * π * (2 : ℝ) ^ k) * (N : ℝ) ^ ((-1 : ℝ) + (k : ℝ)) := by
        rw [← Real.rpow_natCast (N : ℝ) k, Real.rpow_add hNpos (-1) (k : ℝ)]
        ring
      rw [heq]
      have heq2 :
          (N : ℝ) ^ ((k : ℝ) - 1) = (1 : ℝ) * (N : ℝ) ^ ((-1 : ℝ) + (k : ℝ)) := by
        rw [one_mul]
        congr 1
        ring
      rw [heq2]
      exact mul_le_mul_of_nonneg_right hconst1 (Real.rpow_nonneg (le_of_lt hNpos) _)
    have hB' : (N : ℝ) ^ (-1 : ℝ) * (2 * π * ((2 : ℝ) ^ k * (N : ℝ) ^ k))
        ≤ (N : ℝ) ^ (-1 : ℝ) * (2 * π * (((2 * N + k : ℕ) : ℝ) ^ k)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_lo (le_of_lt h2πpos))
        (Real.rpow_nonneg (le_of_lt hNpos) _)
    exact le_trans hnum_up (le_trans hA' hB')
  have hrhi : lam ≤ (N : ℝ) ^ (-1 : ℝ) := by
    rw [← hlam_eq] at hcore_up
    exact le_of_mul_le_mul_right hcore_up (mul_pos h2πpos hden_pos)
  exact zeta_block_prefix_collapse k (by omega) t N lam x htpos hkN hlam_def hx1 hx2 hrlo hrhi

/-- **R4b — the `k = 3` seam (third-derivative regime).**  On the window
`t ∈ [27π·N, N²/2]` with floor `N ≥ 3`, the prefix block collapses to
`288·N^{5/6}`.  Mirrors `zeta_block_window_three`, then `zeta_block_prefix_collapse 3`. -/
theorem zeta_seam_prefix (t : ℝ) (N : ℕ) (x : ℤ) (hN3 : 3 ≤ N)
    (hlo : 27 * π * (N : ℝ) ≤ t)
    (hhi : t ≤ (N : ℝ) ^ ((3 : ℝ) - 1) / ((3 - 1).factorial : ℝ))
    (hx1 : (N : ℤ) < x) (hx2 : x ≤ 2 * N) :
    ‖∑ n ∈ Finset.Ioc (N : ℤ) x, eR (phi t n)‖
      ≤ 288 * (N : ℝ) ^ (1 - 1 / ((2 : ℝ) ^ 3 - 2)) := by
  have hNRpos : (0 : ℝ) < (N : ℝ) := by linarith [show (3 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN3]
  have hπpos : (0 : ℝ) < π := Real.pi_pos
  have h2πpos : (0 : ℝ) < 2 * π := by positivity
  have htpos : 0 < t := lt_of_lt_of_le (mul_pos (by positivity) hNRpos) hlo
  have hbaseN : 0 < 2 * N + 3 := by omega
  have hbase_pos : (0 : ℝ) < ((2 * N + 3 : ℕ) : ℝ) := by exact_mod_cast hbaseN
  have hden_pos : (0 : ℝ) < ((2 * N + 3 : ℕ) : ℝ) ^ 3 := pow_pos hbase_pos 3
  have hDne : (((2 * N + 3 : ℕ) : ℝ) ^ 3) ≠ 0 := ne_of_gt hden_pos
  have hfac2 : ((3 - 1).factorial : ℝ) = 2 := by norm_num [Nat.factorial]
  set lam : ℝ := t / (2 * π) * ((3 - 1).factorial : ℝ) * (((2 * N + 3 : ℕ) : ℝ) ^ 3)⁻¹
    with hlam_def
  have hlam_eq0 :
      lam * (2 * π * (((2 * N + 3 : ℕ) : ℝ) ^ 3)) = t * ((3 - 1).factorial : ℝ) := by
    rw [hlam_def]; field_simp
  have hlam_eq : lam * (2 * π * (((2 * N + 3 : ℕ) : ℝ) ^ 3)) = 2 * t := by
    rw [hlam_eq0, hfac2]; ring
  have hue : (N : ℝ) ^ ((3 : ℝ) - 1) / ((3 - 1).factorial : ℝ) = (N : ℝ) ^ 2 / 2 := by
    have e2 : ((3 : ℝ) - 1) = ((2 : ℕ) : ℝ) := by norm_num
    rw [hfac2, e2, Real.rpow_natCast]
  rw [hue] at hhi
  have hden_up : ((2 * N + 3 : ℕ) : ℝ) ^ 3 ≤ 27 * (N : ℝ) ^ 3 := by
    have h : ((2 * N + 3 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
      have hn : 2 * N + 3 ≤ 3 * N := by omega
      calc ((2 * N + 3 : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by exact_mod_cast hn
        _ = 3 * (N : ℝ) := by push_cast; ring
    calc ((2 * N + 3 : ℕ) : ℝ) ^ 3 ≤ (3 * (N : ℝ)) ^ 3 :=
          pow_le_pow_left₀ (by positivity) h 3
      _ = 27 * (N : ℝ) ^ 3 := by ring
  have hden_lo : 8 * (N : ℝ) ^ 3 ≤ ((2 * N + 3 : ℕ) : ℝ) ^ 3 := by
    have h : 2 * (N : ℝ) ≤ ((2 * N + 3 : ℕ) : ℝ) := by
      have hn : 2 * N ≤ 2 * N + 3 := by omega
      calc 2 * (N : ℝ) = ((2 * N : ℕ) : ℝ) := by push_cast; ring
        _ ≤ ((2 * N + 3 : ℕ) : ℝ) := by exact_mod_cast hn
    calc 8 * (N : ℝ) ^ 3 = (2 * (N : ℝ)) ^ 3 := by ring
      _ ≤ ((2 * N + 3 : ℕ) : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) h 3
  have hprod : (N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ 3 = (N : ℝ) := by
    rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hNRpos,
        show (-2 : ℝ) + ((3 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
  have hcore_lo :
      (N : ℝ) ^ (-2 : ℝ) * (2 * π * (((2 * N + 3 : ℕ) : ℝ) ^ 3)) ≤ 2 * t := by
    have hA : (N : ℝ) ^ (-2 : ℝ) * (2 * π * (((2 * N + 3 : ℕ) : ℝ) ^ 3))
        ≤ (N : ℝ) ^ (-2 : ℝ) * (2 * π * (27 * (N : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_up (le_of_lt h2πpos))
        (Real.rpow_nonneg (le_of_lt hNRpos) _)
    have hB : (N : ℝ) ^ (-2 : ℝ) * (2 * π * (27 * (N : ℝ) ^ 3)) = 54 * π * (N : ℝ) := by
      rw [show (N : ℝ) ^ (-2 : ℝ) * (2 * π * (27 * (N : ℝ) ^ 3))
            = 2 * π * 27 * ((N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ 3) by ring, hprod]
      ring
    calc (N : ℝ) ^ (-2 : ℝ) * (2 * π * (((2 * N + 3 : ℕ) : ℝ) ^ 3))
        ≤ 54 * π * (N : ℝ) := by rw [← hB]; exact hA
      _ ≤ 2 * t := by linarith only [hlo]
  have hrlo : (N : ℝ) ^ (-3 + 8 / (2 : ℝ) ^ 3) ≤ lam := by
    rw [show (-3 + 8 / (2 : ℝ) ^ 3 : ℝ) = -2 by norm_num]
    rw [← hlam_eq] at hcore_lo
    exact le_of_mul_le_mul_right hcore_lo (mul_pos h2πpos hden_pos)
  have hprod1 : (N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ 3 = (N : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast (N : ℝ) 3, ← Real.rpow_add hNRpos,
        show (-1 : ℝ) + ((3 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hcore_up :
      2 * t ≤ (N : ℝ) ^ (-1 : ℝ) * (2 * π * (((2 * N + 3 : ℕ) : ℝ) ^ 3)) := by
    have hstep : (N : ℝ) ^ (-1 : ℝ) * (2 * π * (8 * (N : ℝ) ^ 3))
        ≤ (N : ℝ) ^ (-1 : ℝ) * (2 * π * (((2 * N + 3 : ℕ) : ℝ) ^ 3)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hden_lo (le_of_lt h2πpos))
        (Real.rpow_nonneg (le_of_lt hNRpos) _)
    have hEq :
        (N : ℝ) ^ (-1 : ℝ) * (2 * π * (8 * (N : ℝ) ^ 3)) = 16 * π * (N : ℝ) ^ 2 := by
      rw [show (N : ℝ) ^ (-1 : ℝ) * (2 * π * (8 * (N : ℝ) ^ 3))
            = 2 * π * 8 * ((N : ℝ) ^ (-1 : ℝ) * (N : ℝ) ^ 3) by ring, hprod1]
      ring
    calc 2 * t ≤ (N : ℝ) ^ 2 := by linarith [hhi]
      _ ≤ 16 * π * (N : ℝ) ^ 2 := by
          linarith only [mul_nonneg
              (show (0 : ℝ) ≤ 16 * π - 1 by linarith [Real.pi_gt_three]) (sq_nonneg (N : ℝ))]
      _ = (N : ℝ) ^ (-1 : ℝ) * (2 * π * (8 * (N : ℝ) ^ 3)) := hEq.symm
      _ ≤ (N : ℝ) ^ (-1 : ℝ) * (2 * π * (((2 * N + 3 : ℕ) : ℝ) ^ 3)) := hstep
  have hrhi : lam ≤ (N : ℝ) ^ (-1 : ℝ) := by
    rw [← hlam_eq] at hcore_up
    exact le_of_mul_le_mul_right hcore_up (mul_pos h2πpos hden_pos)
  exact zeta_block_prefix_collapse 3 (by norm_num) t N lam x htpos hN3 hlam_def hx1 hx2 hrlo hrhi

/-- **R4c — the `k = 2` patch (the COVER residual `[N, 27πN]`, closed).**  On
`N ≤ t ≤ 27π·N` with floor `N ≥ 2`, the prefix block obeys `1348·√N`.  Via the
`k=2` prefix vdC block (`β = 1−4/2² = 0`, so the second term collapses to
`λ^{−1/2}`); razor-thin constants `144·(1.84+7.52) = 1347.84 ≤ 1348`. -/
theorem zeta_patch_prefix (t : ℝ) (N : ℕ) (x : ℤ) (hN2 : 2 ≤ N)
    (hlo : (N : ℝ) ≤ t) (hhi : t ≤ 27 * π * (N : ℝ))
    (hx1 : (N : ℤ) < x) (hx2 : x ≤ 2 * N) :
    ‖∑ n ∈ Finset.Ioc (N : ℤ) x, eR (phi t n)‖ ≤ 1348 * (N : ℝ) ^ (1 / 2 : ℝ) := by
  have hNRpos : (0 : ℝ) < (N : ℝ) := by linarith [show (2 : ℝ) ≤ (N : ℝ) by exact_mod_cast hN2]
  have htpos : 0 < t := lt_of_lt_of_le hNRpos hlo
  set lam : ℝ := t / (2 * π) * ((2 - 1).factorial : ℝ) * (((2 * N + 2 : ℕ) : ℝ) ^ 2)⁻¹
    with hlam_def
  have hvdc := zeta_block_vdC_prefix 2 (by norm_num) t N lam x htpos hN2 hlam_def hx1 hx2
  have e1 : (1 : ℝ) / ((2 : ℝ) ^ 2 - 2) = 1 / 2 := by norm_num
  have e2 : (1 : ℝ) - 4 / (2 : ℝ) ^ 2 = 0 := by norm_num
  rw [e1, e2, Real.rpow_zero, one_mul] at hvdc
  -- λ in closed form
  have hlam2 : lam = t / (2 * π * ((2 * N + 2 : ℕ) : ℝ) ^ 2) := by
    have hfac1 : ((2 - 1).factorial : ℝ) = 1 := by norm_num [Nat.factorial]
    have hπ : π ≠ 0 := ne_of_gt Real.pi_pos
    have hD : ((2 * N + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [hlam_def, hfac1, mul_one]; field_simp
  have hDpos : (0 : ℝ) < ((2 * N + 2 : ℕ) : ℝ) := by positivity
  have hlam_pos : 0 < lam := by rw [hlam2]; positivity
  -- sqrt bridges
  have hsqrt1 : lam ^ (1 / 2 : ℝ) = Real.sqrt lam := (Real.sqrt_eq_rpow lam).symm
  have hsqrtN : (N : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (N : ℝ) := (Real.sqrt_eq_rpow (N : ℝ)).symm
  have hsqrt2 : lam ^ (-(1 / 2) : ℝ) = Real.sqrt lam⁻¹ := by
    rw [Real.rpow_neg (le_of_lt hlam_pos), hsqrt1, ← Real.sqrt_inv]
  -- base-square bounds
  have hD2ge : (4 : ℝ) * (N : ℝ) ^ 2 ≤ ((2 * N + 2 : ℕ) : ℝ) ^ 2 := by
    have h : 2 * (N : ℝ) ≤ ((2 * N + 2 : ℕ) : ℝ) := by push_cast; linarith
    linarith only [pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 2 * (N : ℝ)) h 2]
  have hD2le : ((2 * N + 2 : ℕ) : ℝ) ^ 2 ≤ 9 * (N : ℝ) ^ 2 := by
    have h : ((2 * N + 2 : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      push_cast; linarith
    linarith only [pow_le_pow_left₀ hDpos.le h 2]
  -- term 1:  N·√λ ≤ 1.84·√N   (via N·λ ≤ 27/8, the π cancels)
  have hNlam : (N : ℝ) * lam ≤ 27 / 8 := by
    rw [hlam2]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have hNt : (N : ℝ) * t ≤ 27 * π * (N : ℝ) ^ 2 := by
      linarith only [mul_le_mul_of_nonneg_left hhi (Nat.cast_nonneg (α := ℝ) N)]
    have hRHS : 27 * π * (N : ℝ) ^ 2 ≤ 27 / 8 * (2 * π * ((2 * N + 2 : ℕ) : ℝ) ^ 2) := by
      linarith only [mul_nonneg (le_of_lt Real.pi_pos) (sub_nonneg.mpr hD2ge)]
    linarith
  have hT1 : (N : ℝ) * lam ^ (1 / 2 : ℝ) ≤ 1.84 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hsqrt1, hsqrtN]
    have hT1eq : (N : ℝ) * Real.sqrt lam = Real.sqrt ((N : ℝ) ^ 2 * lam) := by
      rw [Real.sqrt_mul (sq_nonneg (N : ℝ)) lam, Real.sqrt_sq (Nat.cast_nonneg N)]
    have hle : (N : ℝ) ^ 2 * lam ≤ 3.3856 * (N : ℝ) := by
      nlinarith only [hNlam, hNRpos, (Nat.cast_nonneg _ : 0 ≤ ↑N)]
    rw [hT1eq]
    calc Real.sqrt ((N : ℝ) ^ 2 * lam)
        ≤ Real.sqrt (3.3856 * (N : ℝ)) := Real.sqrt_le_sqrt hle
      _ = 1.84 * Real.sqrt (N : ℝ) := by
          rw [Real.sqrt_mul (show (0:ℝ) ≤ 3.3856 by norm_num) (N : ℝ),
            show (3.3856 : ℝ) = 1.84 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- term 2:  λ^{−1/2} = √(λ⁻¹) ≤ 7.52·√N   (needs 18π ≤ 56.5504)
  have hinvlam : lam⁻¹ ≤ 56.5504 * (N : ℝ) := by
    have hlaminv_eq : lam⁻¹ = 2 * π * ((2 * N + 2 : ℕ) : ℝ) ^ 2 / t := by
      rw [hlam2, inv_div]
    rw [hlaminv_eq, div_le_iff₀ htpos]
    have step1 : 2 * π * ((2 * N + 2 : ℕ) : ℝ) ^ 2 ≤ 18 * π * (N : ℝ) ^ 2 := by
      nlinarith only [hNRpos, hhi, hD2le, hlo, (Nat.cast_nonneg _ : 0 ≤ ↑N)]
    have step2 : 18 * π * (N : ℝ) ^ 2 ≤ 56.5504 * (N : ℝ) * t := by
      have hpiN : 18 * π * (N : ℝ) ^ 2 ≤ 56.5504 * (N : ℝ) ^ 2 := by
        nlinarith only [Real.pi_lt_d6, sq_nonneg ↑N, sq_nonneg ↑N]
      have hNt : 56.5504 * (N : ℝ) ^ 2 ≤ 56.5504 * (N : ℝ) * t := by
        nlinarith only [hlo, (Nat.cast_nonneg _ : 0 ≤ ↑N)]
      linarith
    linarith [step1, step2]
  have hT2 : lam ^ (-(1 / 2) : ℝ) ≤ 7.52 * (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hsqrt2, hsqrtN]
    calc Real.sqrt lam⁻¹
        ≤ Real.sqrt (56.5504 * (N : ℝ)) := Real.sqrt_le_sqrt hinvlam
      _ = 7.52 * Real.sqrt (N : ℝ) := by
          rw [Real.sqrt_mul (show (0:ℝ) ≤ 56.5504 by norm_num) (N : ℝ),
            show (56.5504 : ℝ) = 7.52 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- combine
  refine le_trans hvdc ?_
  have hsqrtNnn : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  calc 144 * ((N : ℝ) * lam ^ (1 / 2 : ℝ) + lam ^ (-(1 / 2) : ℝ))
      ≤ 144 * (1.84 * (N : ℝ) ^ (1 / 2 : ℝ) + 7.52 * (N : ℝ) ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hT1 hT2) (by norm_num)
    _ ≤ 1348 * (N : ℝ) ^ (1 / 2 : ℝ) := by nlinarith [hsqrtNnn]

/-! ## R6 — Stone B (part 2): window coverage and the block dispatch -/

/-- **Window coverage.**  If `M²/2 < t ≤ M^{k−1}/(k−1)!` (and `k ≤ M`), then `t`
lies in exactly one factorial-shifted window `[M^{k'−2}/(k'−2)!, M^{k'−1}/(k'−1)!]`
with `4 ≤ k' ≤ k`.  The adjacent windows tile the `t`-axis via
`zeta_block_window_meet`. -/
lemma window_coverage (k : ℕ) (hk : 4 ≤ k) (M : ℕ) (t : ℝ) (_hkM : (k : ℝ) ≤ (M : ℝ))
    (hlo : (M : ℝ) ^ (2 : ℝ) / 2 < t)
    (hhi : t ≤ (M : ℝ) ^ ((k : ℝ) - 1) / ((k - 1).factorial : ℝ)) :
    ∃ k', 4 ≤ k' ∧ k' ≤ k ∧
      (M : ℝ) ^ ((k' : ℝ) - 2) / ((k' - 2).factorial : ℝ) ≤ t ∧
      t ≤ (M : ℝ) ^ ((k' : ℝ) - 1) / ((k' - 1).factorial : ℝ) := by
  clear _hkM
  revert hhi
  induction k, hk using Nat.le_induction with
  | base =>
      intro hhi
      refine ⟨4, le_refl 4, le_refl 4, ?_, hhi⟩
      rw [show ((4 : ℕ) : ℝ) - 2 = (2 : ℝ) from by norm_num,
        show (((4 : ℕ) - 2).factorial : ℝ) = 2 from by norm_num [Nat.factorial]]
      exact le_of_lt hlo
  | succ k hk ih =>
      intro hhi
      by_cases hcase : t ≤ (M : ℝ) ^ ((k : ℝ) - 1) / ((k - 1).factorial : ℝ)
      · obtain ⟨k', h4, hk'k, hl, hu⟩ := ih hcase
        exact ⟨k', h4, le_trans hk'k (Nat.le_succ k), hl, hu⟩
      · push Not at hcase
        refine ⟨k + 1, by omega, le_refl _, ?_, hhi⟩
        rw [zeta_block_window_meet M k]
        exact le_of_lt hcase

/-- **The uniform per-block dispatch.**  For a dyadic block `(M, x']` (`M < x' ≤ 2M`,
floor `M ≥ (k!)^6`, guard `t ≤ M^{k−1}/(k−1)!`, `M ≤ t²`) and `σ` in the strip
`[1−2^{−(k+2)}, 2]`, the weighted block sum is bounded by the absolute constant
`1348`.  A 4-case trichotomy on `t`: Kusmin (`t ≤ M`), patch (`M<t≤27πM`), seam
(`27πM<t≤M²/2`), and the `k'`-window ladder (`M²/2<t`). -/
theorem zeta_block_dispatch (k : ℕ) (hk : 4 ≤ k) (σ t : ℝ)
    (hσlo : 1 - 1 / (2 : ℝ) ^ (k + 2) ≤ σ) (_hσhi : σ ≤ 2) (ht1 : 1 ≤ t)
    (M x' : ℕ) (hM : (k.factorial : ℝ) ^ 6 ≤ (M : ℝ)) (hMx' : M < x') (hx'2 : x' ≤ 2 * M)
    (hMt2 : (M : ℝ) ≤ t ^ 2)
    (hguard : t ≤ (M : ℝ) ^ ((k : ℝ) - 1) / ((k - 1).factorial : ℝ)) :
    ‖∑ n ∈ Finset.Ioc M x', (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖ ≤ 1348 := by
  have hfacpos : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ (M : ℝ) := le_trans (one_le_pow₀ hfacpos) hM
    exact_mod_cast this
  have hMR1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM1
  have hMRpos : (0 : ℝ) < (M : ℝ) := by linarith
  have htpos : 0 < t := by linarith
  have hπpos : (0 : ℝ) < π := Real.pi_pos
  have hx'2Z : (x' : ℤ) ≤ 2 * (M : ℤ) := by exact_mod_cast hx'2
  -- strip facts:  1/2 ≤ σ, and the ε-bound
  have h64 : (64 : ℝ) ≤ (2 : ℝ) ^ (k + 2) := by
    calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
      _ ≤ (2 : ℝ) ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hεbd : (1 : ℝ) / (2 : ℝ) ^ (k + 2) ≤ 1 / 64 :=
    one_div_le_one_div_of_le (by norm_num) h64
  have hσhalf : (1 : ℝ) / 2 ≤ σ := by linarith
  have hσpos : 0 < σ := by linarith
  have hkM : (k : ℝ) ≤ (M : ℝ) := by
    have : (k : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.self_le_factorial k
    calc (k : ℝ) ≤ (k.factorial : ℝ) := this
      _ ≤ (k.factorial : ℝ) ^ 6 := le_self_pow₀ hfacpos (by norm_num)
      _ ≤ (M : ℝ) := hM
  have hM4 : 4 ≤ M := by
    have : (4 : ℝ) ≤ (M : ℝ) := le_trans (by exact_mod_cast hk) hkM
    exact_mod_cast this
  -- the folding helper for cases (ii)–(iv):  M^{−σ}·(C·M^e) ≤ 1348 when e ≤ σ, C ≤ 1348
  have hfin : ∀ C e : ℝ, 0 ≤ C → e ≤ σ → C ≤ 1348 →
      (M : ℝ) ^ (-σ) * (C * (M : ℝ) ^ e) ≤ 1348 := by
    intro C e hC he hC1348
    rw [show (M : ℝ) ^ (-σ) * (C * (M : ℝ) ^ e) = C * (M : ℝ) ^ (e + -σ) from by
      rw [Real.rpow_add hMRpos]; ring]
    have hle1 : (M : ℝ) ^ (e + -σ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hMR1 (by linarith)
    calc C * (M : ℝ) ^ (e + -σ) ≤ C * 1 := mul_le_mul_of_nonneg_left hle1 hC
      _ = C := mul_one C
      _ ≤ 1348 := hC1348
  rcases le_or_gt t (M : ℝ) with hc1 | hc1
  · -- (i) t ≤ M:  Kusmin
    have hpref : ∀ y : ℤ, (M : ℤ) < y → y ≤ (x' : ℤ) →
        ‖∑ n ∈ Finset.Ioc (M : ℤ) y, eR (phi t n)‖ ≤ 2 * π * (2 * (M : ℝ) + 1) / t :=
      fun y hy1 hy2 => zeta_block_kusmin_prefix t htpos M hc1 hM1 y hy1 (le_trans hy2 hx'2Z)
    have hBnn : (0 : ℝ) ≤ 2 * π * (2 * (M : ℝ) + 1) / t := by positivity
    refine le_trans (zeta_weighted_block σ t hσpos M x' hM1 hMx' _ hBnn hpref) ?_
    -- M^{−σ}·(2π(2M+1)/t) ≤ 1348
    have hMM : (M : ℝ) ^ (-σ) * (M : ℝ) = (M : ℝ) ^ (1 - σ) := by
      nth_rewrite 2 [← Real.rpow_one (M : ℝ)]
      rw [← Real.rpow_add hMRpos]; congr 1; ring
    have h1 : (M : ℝ) ^ (-σ) * (2 * (M : ℝ) + 1) ≤ 3 * (M : ℝ) ^ (1 - σ) := by
      have hMsigpos : (0 : ℝ) ≤ (M : ℝ) ^ (-σ) := Real.rpow_nonneg (le_of_lt hMRpos) _
      calc (M : ℝ) ^ (-σ) * (2 * (M : ℝ) + 1)
          ≤ (M : ℝ) ^ (-σ) * (3 * (M : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith [hMR1]) hMsigpos
        _ = 3 * ((M : ℝ) ^ (-σ) * (M : ℝ)) := by ring
        _ = 3 * (M : ℝ) ^ (1 - σ) := by rw [hMM]
    have hM1sig : (M : ℝ) ^ (1 - σ) / t ≤ 1 := by
      rw [div_le_one htpos]
      rcases le_or_gt σ 1 with hs | hs
      · calc (M : ℝ) ^ (1 - σ) ≤ (t ^ 2) ^ (1 - σ) :=
              Real.rpow_le_rpow (le_of_lt hMRpos) hMt2 (by linarith)
          _ = t ^ (2 * (1 - σ)) := by
              rw [← Real.rpow_natCast t 2, ← Real.rpow_mul (le_of_lt htpos)]; norm_num
          _ ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
          _ = t := Real.rpow_one t
      · have : (M : ℝ) ^ (1 - σ) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos hMR1 (by linarith)
        linarith
    have hred : (M : ℝ) ^ (-σ) * (2 * π * (2 * (M : ℝ) + 1) / t)
        ≤ 6 * π * ((M : ℝ) ^ (1 - σ) / t) := by
      rw [show (M : ℝ) ^ (-σ) * (2 * π * (2 * (M : ℝ) + 1) / t)
            = 2 * π * ((M : ℝ) ^ (-σ) * (2 * (M : ℝ) + 1)) / t from by ring,
        show 6 * π * ((M : ℝ) ^ (1 - σ) / t) = 2 * π * (3 * (M : ℝ) ^ (1 - σ)) / t from by ring]
      gcongr
    refine le_trans hred ?_
    have : 6 * π * ((M : ℝ) ^ (1 - σ) / t) ≤ 6 * π * 1 :=
      mul_le_mul_of_nonneg_left hM1sig (by positivity)
    calc 6 * π * ((M : ℝ) ^ (1 - σ) / t) ≤ 6 * π * 1 := this
      _ ≤ 1348 := by linarith only [Real.pi_lt_four]
  · rcases le_or_gt t (27 * π * (M : ℝ)) with hc2 | hc2
    · -- (ii) M < t ≤ 27πM:  patch (k=2)
      have hM2 : 2 ≤ M := by omega
      have hpref : ∀ y : ℤ, (M : ℤ) < y → y ≤ (x' : ℤ) →
          ‖∑ n ∈ Finset.Ioc (M : ℤ) y, eR (phi t n)‖ ≤ 1348 * (M : ℝ) ^ (1 / 2 : ℝ) :=
        fun y hy1 hy2 => zeta_patch_prefix t M y hM2 (le_of_lt hc1) hc2 hy1
          (le_trans hy2 hx'2Z)
      have hBnn : (0 : ℝ) ≤ 1348 * (M : ℝ) ^ (1 / 2 : ℝ) := by positivity
      refine le_trans (zeta_weighted_block σ t hσpos M x' hM1 hMx' _ hBnn hpref) ?_
      exact hfin 1348 (1 / 2) (by norm_num) (by linarith) (by norm_num)
    · rcases le_or_gt t ((M : ℝ) ^ ((3 : ℝ) - 1) / ((3 - 1).factorial : ℝ)) with hc3 | hc3
      · -- (iii) 27πM < t ≤ M²/2:  seam (k=3)
        have hM3 : 3 ≤ M := by omega
        have hpref : ∀ y : ℤ, (M : ℤ) < y → y ≤ (x' : ℤ) →
            ‖∑ n ∈ Finset.Ioc (M : ℤ) y, eR (phi t n)‖
              ≤ 288 * (M : ℝ) ^ (1 - 1 / ((2 : ℝ) ^ 3 - 2)) :=
          fun y hy1 hy2 => zeta_seam_prefix t M y hM3 (le_of_lt hc2) hc3 hy1
            (le_trans hy2 hx'2Z)
        have hBnn : (0 : ℝ) ≤ 288 * (M : ℝ) ^ (1 - 1 / ((2 : ℝ) ^ 3 - 2)) := by positivity
        refine le_trans (zeta_weighted_block σ t hσpos M x' hM1 hMx' _ hBnn hpref) ?_
        refine hfin 288 (1 - 1 / ((2 : ℝ) ^ 3 - 2)) (by norm_num) ?_ (by norm_num)
        have : (1 : ℝ) / ((2 : ℝ) ^ 3 - 2) = 1 / 6 := by norm_num
        rw [this]; linarith
      · -- (iv) M²/2 < t ≤ M^{k−1}/(k−1)!:  window ladder
        have hMsqeq : (M : ℝ) ^ ((3 : ℝ) - 1) / ((3 - 1).factorial : ℝ) = (M : ℝ) ^ (2 : ℝ) / 2 := by
          rw [show ((3 : ℝ) - 1) = (2 : ℝ) by norm_num,
            show (((3 : ℕ) - 1).factorial : ℝ) = 2 from by norm_num [Nat.factorial]]
        rw [hMsqeq] at hc3
        obtain ⟨k', h4k', hk'k, hlk', huk'⟩ := window_coverage k hk M t hkM hc3 hguard
        have hMk' : (k'.factorial : ℝ) ^ 6 ≤ (M : ℝ) := by
          refine le_trans ?_ hM
          have : (k'.factorial : ℝ) ≤ (k.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le hk'k
          exact pow_le_pow_left₀ (by positivity) this 6
        have hpref : ∀ y : ℤ, (M : ℤ) < y → y ≤ (x' : ℤ) →
            ‖∑ n ∈ Finset.Ioc (M : ℤ) y, eR (phi t n)‖
              ≤ 288 * (M : ℝ) ^ (1 - 1 / ((2 : ℝ) ^ k' - 2)) :=
          fun y hy1 hy2 => zeta_window_prefix k' h4k' t M y hMk' hlk' huk' hy1
            (le_trans hy2 hx'2Z)
        have hBnn : (0 : ℝ) ≤ 288 * (M : ℝ) ^ (1 - 1 / ((2 : ℝ) ^ k' - 2)) := by positivity
        refine le_trans (zeta_weighted_block σ t hσpos M x' hM1 hMx' _ hBnn hpref) ?_
        refine hfin 288 (1 - 1 / ((2 : ℝ) ^ k' - 2)) (by norm_num) ?_ (by norm_num)
        -- 1 − 1/(2^{k'}−2) ≤ σ,  i.e.  1 − σ ≤ 1/(2^{k'}−2)
        have h2k' : (4 : ℝ) ≤ (2 : ℝ) ^ k' := by
          calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
            _ ≤ (2 : ℝ) ^ k' := pow_le_pow_right₀ (by norm_num) (by omega)
        have hstep1 : (1 : ℝ) / (2 : ℝ) ^ k' ≤ 1 / ((2 : ℝ) ^ k' - 2) :=
          one_div_le_one_div_of_le (by linarith) (by linarith)
        have hstep2 : (1 : ℝ) / (2 : ℝ) ^ (k + 2) ≤ 1 / (2 : ℝ) ^ k' := by
          apply one_div_le_one_div_of_le (by positivity)
          exact pow_le_pow_right₀ (by norm_num) (by omega)
        linarith

lemma sum_Icc_rpow_neg_le' {σ : ℝ} (hσ : 1 ≤ σ) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ) ≤ 1 + Real.log N := by
  have hstep : ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-σ)
      ≤ ∑ n ∈ Finset.Icc 1 N, (n : ℝ) ^ (-(1 : ℝ)) := by
    apply Finset.sum_le_sum
    intro n hn; rw [Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  refine le_trans hstep ?_
  have h := sum_Icc_rpow_neg_le (le_refl (1 : ℝ)) hN
  simpa using h
end Salt.ExpSum

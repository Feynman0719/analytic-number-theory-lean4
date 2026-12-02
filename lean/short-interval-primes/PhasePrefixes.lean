/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import LogPhase
namespace Salt.ExpSum

open Finset Real

/-- Lower sandwich for the consecutive log difference: `1/(n+1) ≤ log(n+1) − log n`
(from `1 − x⁻¹ ≤ log x` at `x = (n+1)/n`). -/
lemma log_succ_sub_ge (n : ℕ) (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hdiv : (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) := by positivity
  have hlog : Real.log (((n : ℝ) + 1) / (n : ℝ))
      = Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
    Real.log_div (ne_of_gt hn1) (ne_of_gt hn0)
  have hkey := Real.one_sub_inv_le_log_of_pos hdiv
  rw [hlog, inv_div] at hkey
  have he : (1 : ℝ) - (n : ℝ) / ((n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by field_simp; ring
  linarith [hkey, he]

/-- Upper sandwich for the consecutive log difference: `log(n+1) − log n ≤ 1/n`
(from `log x ≤ x − 1` at `x = (n+1)/n`). -/
lemma log_succ_sub_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlog : Real.log (((n : ℝ) + 1) / (n : ℝ))
      = Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) :=
    Real.log_div (ne_of_gt hn1) (ne_of_gt hn0)
  have hkey :=
    Real.log_le_sub_one_of_pos (show (0 : ℝ) < ((n : ℝ) + 1) / (n : ℝ) by positivity)
  rw [hlog] at hkey
  have he : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by field_simp; ring
  linarith [hkey, he]

/-! ## R1 — the Kusmin prefix block (`N ≥ t`, general top endpoint `x ≤ 2N`) -/

/-- **The Kusmin–Landau prefix block.**  A prefix `(N, x]` of the dyadic block
`(N, 2N]` (`N < x ≤ 2N`) in the large-argument regime `t ≤ N`.  The bound is the
same `2π(2N+1)/t` as the full block: the phase differences stay in the single
unit interval `[−1+δ, −δ]` on the whole `(N, 2N]`, so any prefix inherits it. -/
theorem zeta_block_kusmin_prefix (t : ℝ) (ht : 0 < t) (N : ℕ) (hN : t ≤ (N : ℝ))
    (hN1 : 1 ≤ N) (x : ℤ) (hx1 : (N : ℤ) < x) (hx2 : x ≤ 2 * N) :
    ‖∑ n ∈ Finset.Ioc (N : ℤ) x, eR (phi t n)‖
      ≤ 2 * π * (2 * (N : ℝ) + 1) / t := by
  set b : ℕ := x.toNat with hb
  have hNb : N < b := by omega
  have hb2N : b ≤ 2 * N := by omega
  set f : ℕ → ℝ := fun j => phi t (j : ℤ) with hf
  set δ : ℝ := t / (2 * π * (2 * (N : ℝ) + 1)) with hδ
  -- reindex the ℤ-window to a ℕ-window and switch eR → eK
  have hsum : ∑ n ∈ Finset.Ioc (N : ℤ) x, eR (phi t n)
      = ∑ n ∈ Finset.Ioc N b, eK (f n) := by
    apply Finset.sum_nbij' (i := fun n : ℤ => n.toNat) (j := fun k : ℕ => (k : ℤ))
    · intro n hn; rw [Finset.mem_Ioc] at hn ⊢; omega
    · intro k hk; rw [Finset.mem_Ioc] at hk ⊢; omega
    · intro n hn; rw [Finset.mem_Ioc] at hn; omega
    · intro k hk; rw [Finset.mem_Ioc] at hk; omega
    · intro n hn; rw [Finset.mem_Ioc] at hn
      rw [eR_eq_eK]; simp only [hf]
      rw [show ((n.toNat : ℤ)) = n from by omega]
  have hfval : ∀ j : ℕ, f j = -(t / (2 * π)) * Real.log (j : ℝ) := by
    intro j; simp only [hf, phi, Int.cast_natCast]
  have hgval : ∀ m : ℕ, f (m + 1) - f m
      = -(t / (2 * π)) * (Real.log ((m : ℝ) + 1) - Real.log (m : ℝ)) := by
    intro m; rw [hfval (m + 1), hfval m]; push_cast; ring
  have hApos : 0 < t / (2 * π) := div_pos ht (by positivity)
  have hpi1 : (1 : ℝ) ≤ π := le_of_lt (lt_trans (by norm_num) Real.pi_gt_three)
  have hδ2π : δ ≤ 1 / (2 * π) := by
    rw [hδ, div_le_div_iff₀ (by positivity) (by positivity)]
    have ht2N1 : t ≤ 2 * (N : ℝ) + 1 := by linarith [hN, Nat.cast_nonneg (α := ℝ) N]
    linarith only [mul_nonneg (le_of_lt Real.pi_pos) (sub_nonneg.mpr ht2N1)]
  have hδ12 : δ ≤ 1 / 2 := by
    have h : 1 / (2 * π) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hpi1]
    linarith [hδ2π]
  have hδ0 : 0 < δ := by rw [hδ]; exact div_pos ht (by positivity)
  have hg_ub : ∀ n : ℕ, N < n → n ≤ b →
      f (n + 1) - f n ≤ ((-1 : ℤ) : ℝ) + 1 - δ := by
    intro n hlt hle
    have hle2N : n ≤ 2 * N := le_trans hle hb2N
    have hn1 : 1 ≤ n := by omega
    have hLlb := log_succ_sub_ge n hn1
    have hn12N : (n : ℝ) + 1 ≤ 2 * (N : ℝ) + 1 := by
      have : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hle2N
      linarith
    have hstep1 : t / (2 * π) * (1 / ((n : ℝ) + 1))
        ≤ t / (2 * π) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hLlb (le_of_lt hApos)
    have hstep2 : δ ≤ t / (2 * π) * (1 / ((n : ℝ) + 1)) := by
      rw [mul_one_div, hδ, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hn12N
          (mul_nonneg (le_of_lt ht) (le_of_lt (show (0 : ℝ) < 2 * π by positivity)))]
    have hcomb : δ ≤ t / (2 * π) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) :=
      le_trans hstep2 hstep1
    rw [hgval n, neg_mul]; push_cast; linarith [hcomb]
  have hg_lb : ∀ n : ℕ, N < n → n ≤ b →
      ((-1 : ℤ) : ℝ) + δ ≤ f (n + 1) - f n := by
    intro n hlt hle
    have hn1 : 1 ≤ n := by omega
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hLub := log_succ_sub_le n hn1
    have htn : t ≤ (n : ℝ) := by
      have : (N : ℝ) < (n : ℝ) := by exact_mod_cast hlt
      linarith
    have hstep1 : t / (2 * π) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ))
        ≤ t / (2 * π) * (1 / (n : ℝ)) :=
      mul_le_mul_of_nonneg_left hLub (le_of_lt hApos)
    have hbound : t / (2 * π) * (1 / (n : ℝ)) ≤ 1 - δ := by
      rw [mul_one_div, div_div]
      have h1 : t / (2 * π * (n : ℝ)) ≤ 1 / (2 * π) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith only [mul_nonneg (le_of_lt Real.pi_pos) (sub_nonneg.mpr htn)]
      have h3 : 1 / (2 * π) + 1 / (2 * π) ≤ 1 := by
        rw [← add_div, div_le_one (by positivity)]; linarith only [hpi1]
      linarith [h1, hδ2π, h3]
    have hcomb : t / (2 * π) * (Real.log ((n : ℝ) + 1) - Real.log (n : ℝ)) ≤ 1 - δ :=
      le_trans hstep1 hbound
    rw [hgval n, neg_mul]; push_cast; linarith [hcomb]
  have hmono : ∀ n : ℕ, N < n → n < b →
      f (n + 1) - f n ≤ f (n + 1 + 1) - f (n + 1) := by
    intro n hlt hlt2
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith
    have hratio : ((n : ℝ) + 2) / ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) / (n : ℝ) := by
      rw [div_le_div_iff₀ hn1 hn0]; linarith only [hδ0, hδ12]
    have hlogle :=
      Real.log_le_log (show (0 : ℝ) < ((n : ℝ) + 2) / ((n : ℝ) + 1) by positivity) hratio
    rw [Real.log_div (by positivity) (ne_of_gt hn1),
      Real.log_div (ne_of_gt hn1) (ne_of_gt hn0)] at hlogle
    have he2 : f (n + 1 + 1) - f (n + 1)
        = -(t / (2 * π)) * (Real.log ((n : ℝ) + 2) - Real.log ((n : ℝ) + 1)) := by
      rw [hfval (n + 1 + 1), hfval (n + 1)]; push_cast; ring
    rw [hgval n, he2, neg_mul, neg_mul]
    linarith [mul_le_mul_of_nonneg_left hlogle (le_of_lt hApos)]
  have hkl := kusmin_landau (f := f) (a := N) (b := b) (δ := δ) (m := -1)
    hδ0 hδ12 hg_lb hg_ub hmono
  rw [hsum]
  refine le_trans hkl (le_of_eq ?_)
  rw [hδ, one_div_div]

/-! ## R2 — the van der Corput prefix block (explicit engine constant 144) -/

/-- `2k ≤ 2^k` for `k ≥ 2` (the `c`-grade exponent bound `4k/2^k ≤ 2`). -/
lemma two_mul_le_two_pow (k : ℕ) (hk : 2 ≤ k) : 2 * k ≤ 2 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ K hK ih =>
    have h2K : 2 ≤ 2 ^ K :=
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
    calc 2 * (K + 1) = 2 * K + 2 := by ring
      _ ≤ 2 ^ K + 2 ^ K := by omega
      _ = 2 ^ (K + 1) := by rw [pow_succ]; ring

/-- Monotonicity of the vdC bound constant: enlarging `C` preserves the bound
(the RHS bracket `c^{4/2^k}·(…)` is nonnegative). -/
lemma isVdCBound_mono {k : ℕ} {C C' : ℝ} (hC : IsVdCBound k C) (hCC' : C ≤ C') :
    IsVdCBound k C' := by
  intro f a b lam c hab hlam hc hlo hhi
  refine le_trans (hC f a b lam c hab hlam hc hlo hhi) ?_
  have hX1 : (0 : ℝ) ≤ c ^ (4 / (2 : ℝ) ^ k) := Real.rpow_nonneg (by linarith) _
  have hbase : (0 : ℝ) ≤ (b : ℝ) - a := by
    have : (a : ℝ) ≤ b := by exact_mod_cast hab
    linarith
  have hX2 : (0 : ℝ) ≤ ((b : ℝ) - a) * lam ^ (1 / ((2 : ℝ) ^ k - 2))
      + ((b : ℝ) - a) ^ (1 - 4 / (2 : ℝ) ^ k) * lam ^ (-(1 / ((2 : ℝ) ^ k - 2))) :=
    add_nonneg
      (mul_nonneg hbase (le_of_lt (Real.rpow_pos_of_pos hlam _)))
      (mul_nonneg (Real.rpow_nonneg hbase _) (le_of_lt (Real.rpow_pos_of_pos hlam _)))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC' hX1) hX2

/-- **The k-uniform van der Corput engine constant.**  `IsVdCBound k 16` for
every `k ≥ 2`: `16` is the fixed point of `C ↦ 4√C`.  Base `IsVdCBound 2 8 ≤ 16`
by `C`-monotonicity; step `4·√16 = 16` exactly.  A reusable gift beyond this node. -/
lemma isVdCBound_16 (k : ℕ) (hk : 2 ≤ k) : IsVdCBound k 16 := by
  induction k, hk using Nat.le_induction with
  | base => exact isVdCBound_mono isVdCBound_two (by norm_num)
  | succ K hK ih =>
    have hsqrt : (4 : ℝ) * Real.sqrt 16 = 16 := by
      have h : Real.sqrt 16 = 4 := by
        rw [show (16 : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
      rw [h]; norm_num
    have := isVdCBound_succ K hK 16 (by norm_num) ih
    rwa [hsqrt] at this

/-- **The van der Corput prefix block, explicit constant 144.**  For `k ≥ 2` and a
prefix `(N, x]` of `(N, 2N]` (`N < x ≤ 2N`), with `λ` the honest lower bound on the
`k`-th-derivative magnitude, the block obeys
`‖∑_{N<n≤x} n^{−it}‖ ≤ 144·(N·λ^α + N^β·λ^{−α})` (`α = 1/(2^k−2)`, `β = 1−4/2^k`).
`144 = 16·9`: the engine constant `16` times the `c`-grade `c^{4/2^k} ≤ 3^{4k/2^k} ≤ 9`. -/
theorem zeta_block_vdC_prefix (k : ℕ) (hk : 2 ≤ k)
    (t : ℝ) (N : ℕ) (lam : ℝ) (x : ℤ) (ht : 0 < t) (hkN : k ≤ N)
    (hlam : lam = t / (2 * π) * ((k - 1).factorial : ℝ) * (((2 * N + k : ℕ) : ℝ) ^ k)⁻¹)
    (hx1 : (N : ℤ) < x) (hx2 : x ≤ 2 * N) :
    ‖∑ n ∈ Finset.Ioc (N : ℤ) x, eR (phi t n)‖
      ≤ 144 * ((N : ℝ) * lam ^ (1 / ((2 : ℝ) ^ k - 2))
          + (N : ℝ) ^ (1 - 4 / (2 : ℝ) ^ k) * lam ^ (-(1 / ((2 : ℝ) ^ k - 2)))) := by
  obtain ⟨i, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hlam
  have hN1 : 1 ≤ N := by omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have htp : (0 : ℝ) < t / (2 * π) := div_pos ht (by positivity)
  have hfacpos : (0 : ℝ) < (i.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos i
  set g : ℤ → ℝ := fun m => (-1 : ℝ) ^ (i + 1) * phi t m with hg
  have hlampos : (0 : ℝ) < lam := by
    rw [hlam]; exact mul_pos (mul_pos htp hfacpos) (inv_pos.mpr (by positivity))
  -- window ratio c = (2N+k)^k/N^k ≤ 3^k, and c^{4/2^k} ≤ 9
  set cc : ℝ := ((2 * N + (i + 1) : ℕ) : ℝ) ^ (i + 1) / (N : ℝ) ^ (i + 1) with hcc
  have hNk_pos : (0 : ℝ) < (N : ℝ) ^ (i + 1) := by positivity
  have hnum_pos : (0 : ℝ) < ((2 * N + (i + 1) : ℕ) : ℝ) ^ (i + 1) := by positivity
  have hNle2N : (N : ℝ) ≤ ((2 * N + (i + 1) : ℕ) : ℝ) := by push_cast; linarith
  have hcc1 : 1 ≤ cc := by
    rw [hcc, one_le_div hNk_pos]
    exact pow_le_pow_left₀ (le_of_lt hNR) hNle2N _
  have hcc0 : (0 : ℝ) ≤ cc := le_trans zero_le_one hcc1
  have hratio : ((2 * N + (i + 1) : ℕ) : ℝ) / (N : ℝ) ≤ 3 := by
    rw [div_le_iff₀ hNR]; push_cast
    have : (i : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hkN
    linarith
  have hcc3 : cc ≤ (3 : ℝ) ^ (i + 1) := by
    rw [hcc, ← div_pow]
    exact pow_le_pow_left₀ (by positivity) hratio _
  have hclam : cc * lam = t / (2 * π) * (i.factorial : ℝ) * ((N : ℝ) ^ (i + 1))⁻¹ := by
    rw [hcc, hlam]
    have h1 : ((2 * N + (i + 1) : ℕ) : ℝ) ^ (i + 1) ≠ 0 := ne_of_gt hnum_pos
    have h2 : ((N : ℝ) ^ (i + 1)) ≠ 0 := ne_of_gt hNk_pos
    field_simp
  -- the c-grade constant: cc^{4/2^{i+1}} ≤ 9
  have hcc9 : cc ^ (4 / (2 : ℝ) ^ (i + 1)) ≤ 9 := by
    have h1 : cc ^ (4 / (2 : ℝ) ^ (i + 1))
        ≤ ((3 : ℝ) ^ (i + 1)) ^ (4 / (2 : ℝ) ^ (i + 1)) :=
      Real.rpow_le_rpow hcc0 hcc3 (by positivity)
    refine le_trans h1 ?_
    rw [← Real.rpow_natCast (3 : ℝ) (i + 1), ← Real.rpow_mul (by norm_num)]
    have hle2 : ((i + 1 : ℕ) : ℝ) * (4 / (2 : ℝ) ^ (i + 1)) ≤ 2 := by
      have hpp : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
      have hnat : 2 * (i + 1) ≤ 2 ^ (i + 1) := two_mul_le_two_pow (i + 1) (by omega)
      have hnatR : (2 : ℝ) * ((i : ℝ) + 1) ≤ (2 : ℝ) ^ (i + 1) := by
        have h := (Nat.cast_le (α := ℝ)).mpr hnat; push_cast at h; linarith
      rw [← mul_div_assoc, div_le_iff₀ hpp]; push_cast; linarith only [hnatR]
    calc (3 : ℝ) ^ (((i + 1 : ℕ) : ℝ) * (4 / (2 : ℝ) ^ (i + 1)))
        ≤ (3 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hle2
      _ = 9 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
  -- apply the engine at a = N, b = x
  have hab : (N : ℤ) ≤ x := le_of_lt hx1
  have hbase := isVdCBound_16 (i + 1) hk g (N : ℤ) x lam cc hab hlampos hcc1
    (fun n h1 h2 => by rw [hlam]; exact (zeta_dk_window t ht i N hN1 n h1 (by omega)).1)
    (fun n h1 h2 => by rw [hclam]; exact (zeta_dk_window t ht i N hN1 n h1 (by omega)).2)
  have hnorm : ‖∑ n ∈ Finset.Ioc (N : ℤ) x, eR (g n)‖
      = ‖∑ n ∈ Finset.Ioc (N : ℤ) x, eR (phi t n)‖ := by
    simp only [hg]; exact norm_sum_eR_signed _ (phi t) (i + 1)
  rw [← hnorm]
  refine le_trans hbase ?_
  -- prefix length (x − N) ≤ N; sharpen the bracket
  set α : ℝ := 1 / ((2 : ℝ) ^ (i + 1) - 2) with hα
  set β : ℝ := 1 - 4 / (2 : ℝ) ^ (i + 1) with hβ
  have hβ0 : (0 : ℝ) ≤ β := by
    rw [hβ]; have : (4 : ℝ) ≤ (2 : ℝ) ^ (i + 1) := by
      calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
        _ ≤ (2 : ℝ) ^ (i + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have hpp : (0 : ℝ) < (2 : ℝ) ^ (i + 1) := by positivity
    rw [sub_nonneg, div_le_one hpp]; linarith
  have hxNnn : (0 : ℝ) ≤ (x : ℝ) - (N : ℤ) := by
    have : (N : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_of_lt hx1
    push_cast; linarith
  have hxNle : (x : ℝ) - (N : ℤ) ≤ (N : ℝ) := by
    have : (x : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hx2
    push_cast; linarith
  have hlamα : (0 : ℝ) ≤ lam ^ α := le_of_lt (Real.rpow_pos_of_pos hlampos _)
  have hlamnα : (0 : ℝ) ≤ lam ^ (-α) := le_of_lt (Real.rpow_pos_of_pos hlampos _)
  have hbrk : ((x : ℝ) - (N : ℤ)) * lam ^ α
        + ((x : ℝ) - (N : ℤ)) ^ β * lam ^ (-α)
      ≤ (N : ℝ) * lam ^ α + (N : ℝ) ^ β * lam ^ (-α) := by
    apply add_le_add
    · exact mul_le_mul_of_nonneg_right hxNle hlamα
    · exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hxNnn hxNle hβ0) hlamnα
  have hbx_nonneg : (0 : ℝ) ≤ ((x : ℝ) - (N : ℤ)) * lam ^ α
      + ((x : ℝ) - (N : ℤ)) ^ β * lam ^ (-α) :=
    add_nonneg (mul_nonneg hxNnn hlamα)
      (mul_nonneg (Real.rpow_nonneg hxNnn _) hlamnα)
  have hcoef : 16 * cc ^ (4 / (2 : ℝ) ^ (i + 1)) ≤ 144 := by
    linarith only [hcc9]
  calc 16 * cc ^ (4 / (2 : ℝ) ^ (i + 1))
        * (((x : ℝ) - (N : ℤ)) * lam ^ α + ((x : ℝ) - (N : ℤ)) ^ β * lam ^ (-α))
      ≤ 144 * (((x : ℝ) - (N : ℤ)) * lam ^ α
          + ((x : ℝ) - (N : ℤ)) ^ β * lam ^ (-α)) :=
        mul_le_mul_of_nonneg_right hcoef hbx_nonneg
    _ ≤ 144 * ((N : ℝ) * lam ^ α + (N : ℝ) ^ β * lam ^ (-α)) :=
        mul_le_mul_of_nonneg_left hbrk (by norm_num)

/-! ## R5 — Stone B (part 1): the `n^{−s}` split and antitone Abel weighting -/

/-- **The `n^{−s}` weight split.**  For `n ≥ 1`, `s = σ + it`,
`n^{−s} = n^{−σ}·e(φ_t(n))`: the modulus `n^{−σ}` times the ζ-phase. -/
lemma cpow_weight_split (σ t : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))
      = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * eR (phi t (n : ℤ)) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hn
  have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, Complex.ofReal_log hn0.le]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt Real.pi_pos)
  rw [Complex.cpow_def_of_ne_zero hnC, hlog, Real.rpow_def_of_pos hn0,
    Complex.ofReal_exp, eR, ← Complex.exp_add]
  congr 1
  push_cast [phi]
  field_simp
  ring

/-- **Antitone Abel weighting with a prefix phase bound.**  If the weights `w`
are antitone and nonnegative on `(M, x]` and every prefix `∑_{M<n≤k} z n`
(`M < k ≤ x`) has norm `≤ B` (`0 ≤ B`), then the weighted sum obeys
`‖∑_{M<n≤x} w n · z n‖ ≤ w(M+1)·B`.  (ℕ Abel by parts + telescoping.) -/
lemma abel_antitone_prefix (M x : ℕ) (hMx : M < x) (w : ℕ → ℝ) (z : ℕ → ℂ)
    (B : ℝ) (_hB : 0 ≤ B) (hwnn : ∀ n, M < n → n ≤ x → 0 ≤ w n)
    (hwanti : ∀ n, M < n → n < x → w (n + 1) ≤ w n)
    (hpref : ∀ k, M < k → k ≤ x → ‖∑ n ∈ Finset.Ioc M k, z n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc M x, ((w n : ℝ) : ℂ) * z n‖ ≤ w (M + 1) * B := by
  set W : ℕ → ℂ := fun i => ((w i : ℝ) : ℂ) with hWdef
  set S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Ioc M k, z n with hSdef
  have hSsucc : ∀ k, M ≤ k → S (k + 1) = S k + z (k + 1) := fun k hk => by
    simp only [hSdef]; exact Finset.sum_Ioc_succ_top hk _
  -- the clean Abel identity
  have hident : ∀ y, M + 1 ≤ y →
      ∑ n ∈ Finset.Ioc M y, W n * z n
        = W y * S y + ∑ i ∈ Finset.Ico (M + 1) y, (W i - W (i + 1)) * S i := by
    intro y hy
    induction y, hy using Nat.le_induction with
    | base =>
        have hS1 : S (M + 1) = z (M + 1) := by
          simp only [hSdef]
          rw [Finset.sum_Ioc_succ_top (le_refl M), Finset.Ioc_self, Finset.sum_empty, zero_add]
        rw [Finset.Ico_self, Finset.sum_empty, add_zero, hS1,
          Finset.sum_Ioc_succ_top (le_refl M), Finset.Ioc_self, Finset.sum_empty, zero_add]
    | succ y hy ih =>
        have hMy : M ≤ y := le_trans (Nat.le_succ M) hy
        rw [Finset.sum_Ioc_succ_top hMy, ih, Finset.sum_Ico_succ_top hy, hSsucc y hMy]
        ring
  -- bound the identity
  rw [hident x hMx]
  refine le_trans (norm_add_le _ _) ?_
  have hb1 : ‖W x * S x‖ ≤ w x * B := by
    rw [norm_mul, hWdef]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (hwnn x hMx (le_refl x))]
    exact mul_le_mul_of_nonneg_left (hpref x hMx (le_refl x)) (hwnn x hMx (le_refl x))
  have hb2 : ‖∑ i ∈ Finset.Ico (M + 1) x, (W i - W (i + 1)) * S i‖
      ≤ (w (M + 1) - w x) * B := by
    refine le_trans (norm_sum_le _ _) ?_
    have hterm : ∀ i ∈ Finset.Ico (M + 1) x,
        ‖(W i - W (i + 1)) * S i‖ ≤ (w i - w (i + 1)) * B := by
      intro i hi
      rw [Finset.mem_Ico] at hi
      have hMi : M < i := by omega
      have hix : i < x := hi.2
      have hnn : 0 ≤ w i - w (i + 1) := by linarith [hwanti i hMi hix]
      rw [norm_mul, hWdef]
      have hnorm : ‖((w i : ℝ) : ℂ) - ((w (i + 1) : ℝ) : ℂ)‖ = w i - w (i + 1) := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      rw [hnorm]
      exact mul_le_mul_of_nonneg_left (hpref i hMi (le_of_lt hix)) hnn
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_mul]
    have htel : ∀ y, M + 1 ≤ y →
        ∑ i ∈ Finset.Ico (M + 1) y, (w i - w (i + 1)) = w (M + 1) - w y := by
      intro y hy
      induction y, hy using Nat.le_induction with
      | base => rw [Finset.Ico_self, Finset.sum_empty]; ring
      | succ y hy ih => rw [Finset.sum_Ico_succ_top hy, ih]; ring
    rw [htel x hMx]
  refine le_trans (add_le_add hb1 hb2) (le_of_eq ?_)
  ring

/-- **The weighted block bound.**  Given a uniform phase-prefix bound `B` on the
block `(M, x]` (`M < x`), the `n^{−s}`-weighted sum obeys
`‖∑_{M<n≤x} n^{−s}‖ ≤ M^{−σ}·B`.  Abel weighting by the antitone modulus
`n^{−σ}`, folded into `(M+1)^{−σ} ≤ M^{−σ}`. -/
lemma zeta_weighted_block (σ t : ℝ) (hσ : 0 < σ) (M x : ℕ) (hM1 : 1 ≤ M) (hMx : M < x)
    (B : ℝ) (hB : 0 ≤ B)
    (hpref : ∀ y : ℤ, (M : ℤ) < y → y ≤ (x : ℤ) →
      ‖∑ n ∈ Finset.Ioc (M : ℤ) y, eR (phi t n)‖ ≤ B) :
    ‖∑ n ∈ Finset.Ioc M x, (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))‖
      ≤ (M : ℝ) ^ (-σ) * B := by
  have hσle : -σ ≤ 0 := by linarith
  -- ℤ → ℕ reindex for the phase prefix sums
  have hreindex : ∀ k : ℕ, ∑ n ∈ Finset.Ioc (M : ℤ) (k : ℤ), eR (phi t n)
      = ∑ n ∈ Finset.Ioc M k, eR (phi t (n : ℤ)) := by
    intro k
    apply Finset.sum_nbij' (i := fun n : ℤ => n.toNat) (j := fun m : ℕ => (m : ℤ))
    · intro n hn; rw [Finset.mem_Ioc] at hn ⊢; omega
    · intro m hm; rw [Finset.mem_Ioc] at hm ⊢; omega
    · intro n hn; rw [Finset.mem_Ioc] at hn; omega
    · intro m hm; rw [Finset.mem_Ioc] at hm; omega
    · intro n hn; rw [Finset.mem_Ioc] at hn; rw [show ((n.toNat : ℤ)) = n from by omega]
  -- rewrite the summand n^{-s} = n^{-σ}·e(φ)
  have hcong : ∑ n ∈ Finset.Ioc M x, (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * Complex.I))
      = ∑ n ∈ Finset.Ioc M x, (((n : ℝ) ^ (-σ) : ℝ) : ℂ) * eR (phi t (n : ℤ)) := by
    apply Finset.sum_congr rfl
    intro n hn; rw [Finset.mem_Ioc] at hn
    exact cpow_weight_split σ t (by omega)
  rw [hcong]
  -- Abel weighting
  have habel := abel_antitone_prefix M x hMx (fun n => (n : ℝ) ^ (-σ))
    (fun n => eR (phi t (n : ℤ))) B hB
    (fun n hn _ => Real.rpow_nonneg (Nat.cast_nonneg n) _)
    (fun n hn _ => by
      have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      exact Real.rpow_le_rpow_of_nonpos hn0 (by exact_mod_cast Nat.le_succ n) hσle)
    (fun k hk hkx => by
      show ‖∑ n ∈ Finset.Ioc M k, eR (phi t (n : ℤ))‖ ≤ B
      rw [← hreindex k]
      exact hpref (k : ℤ) (by exact_mod_cast hk) (by exact_mod_cast hkx))
  refine le_trans habel ?_
  have hstep : ((M + 1 : ℕ) : ℝ) ^ (-σ) ≤ (M : ℝ) ^ (-σ) := by
    have hM0 : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM1
    exact Real.rpow_le_rpow_of_nonpos hM0 (by push_cast; linarith) hσle
  exact mul_le_mul_of_nonneg_right hstep hB

/-! ## R7 — Stone C (part 1): the head and ladder sums -/

/-- **Summand-generic dyadic split** (ℕ form).  `Ioc N₀ (2^J·N₀)` telescopes into
`J` dyadic blocks.  The proof never inspects the summand. -/
lemma dyadic_sum_split_gen {A : Type*} [AddCommMonoid A] (g : ℕ → A) (N₀ : ℕ) :
    ∀ J : ℕ, ∑ n ∈ Finset.Ioc N₀ (2 ^ J * N₀), g n
      = ∑ j ∈ Finset.range J, ∑ n ∈ Finset.Ioc (2 ^ j * N₀) (2 ^ (j + 1) * N₀), g n := by
  intro J
  induction J with
  | zero => simp
  | succ J ih =>
      have hmono1 : N₀ ≤ 2 ^ J * N₀ := Nat.le_mul_of_pos_left N₀ (by positivity)
      have hmono2 : 2 ^ J * N₀ ≤ 2 ^ (J + 1) * N₀ :=
        Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ J)) (le_refl N₀)
      rw [Finset.sum_range_succ, ← ih]
      exact (Finset.sum_Ioc_consecutive g hmono1 hmono2).symm
end Salt.ExpSum

/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import DiscBound
noncomputable section
open Complex Filter Topology Metric DirichletCharacter ArithmeticFunction MeasureTheory

namespace ShortPrimes.ClassicalRegion
open ShortPrimes.Disc

abbrev Zc := riemannZeta₁
lemma Zc_one : Zc 1=1 := riemannZeta₁_one
lemma Zc_eq_of_ne {s : ℂ} (h : s≠1) : Zc s=(s-1)*riemannZeta s := InghamFinish.cleared_value h
lemma Zc_differentiable : Differentiable ℂ Zc := differentiable_riemannZeta₁
lemma logDeriv_zeta_eq {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    logDeriv riemannZeta s = logDeriv Zc s - 1 / (s - 1) := by
  have hs1 : (s : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr hs
  have hloc : Zc =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hs] with z hz'
    exact Zc_eq_of_ne (by simpa using hz')
  have hlogZc : logDeriv Zc s = logDeriv (fun z => (z - 1) * riemannZeta z) s := by
    simp only [logDeriv_apply, hloc.deriv_eq, hloc.eq_of_nhds]
  have hd1 : DifferentiableAt ℂ (fun z : ℂ => z - 1) s := differentiableAt_id.sub_const 1
  have hd2 : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs
  have hmul : logDeriv (fun z => (z - 1) * riemannZeta z) s
      = logDeriv (fun z : ℂ => z - 1) s + logDeriv riemannZeta s :=
    logDeriv_mul s hs1 hz hd1 hd2
  have hlin : logDeriv (fun z : ℂ => z - 1) s = 1 / (s - 1) := by
    rw [logDeriv_apply, deriv_sub_const]; simp
  rw [hlogZc, hmul, hlin]; ring

/-- The real-part form of the pole split, ready for S3d-b. -/
lemma neg_logDeriv_zeta_split {s : ℂ} (hs : s ≠ 1) (hz : riemannZeta s ≠ 0) :
    (-logDeriv riemannZeta s).re = (1 / (s - 1)).re + (-logDeriv Zc s).re := by
  rw [logDeriv_zeta_eq hs hz,
    show -(logDeriv Zc s - 1 / (s - 1)) = 1 / (s - 1) - logDeriv Zc s by ring,
    Complex.sub_re, Complex.neg_re]; ring


lemma Zc_center_lower (t : ℝ) : (1:ℝ)/4≤‖Zc (2+(t:ℂ)*I)‖ := by
  let c : ℂ := 2+(t:ℂ)*I
  have R : c.re=2 := by simp [c]
  have b := (Ingham.right_zeta_lower t).trans (Complex.re_le_norm _)
  change _≤‖Zc c‖
  rw [Zc_eq_of_ne (by intro e; rw [e,one_re] at R; norm_num at R),norm_mul]
  have n := Complex.re_le_norm (c-1)
  rw [sub_re,R,one_re] at n
  exact b.trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith))
noncomputable def M0zeta (t₀ : ℝ) : ℝ := 1 + 5 * (19 / 4 + |t₀|) * (15 / 4 + |t₀|)

/-- `1 ≤ M0zeta t₀`. -/
lemma one_le_M0zeta (t₀ : ℝ) : 1 ≤ M0zeta t₀ := by
  have := abs_nonneg t₀; rw [M0zeta]; nlinarith only [this]

/-- `log(4·M₀ζ(2γ)) ≤ 9·log(|γ|+2)` — the `O(log(|γ|+2))` collapse of the growth quantity
(`4 M₀ζ(2γ) ≤ 100(|γ|+2)²`, `log 100 ≤ 7 log 2 ≤ 7 log(|γ|+2)`). -/
lemma log_4M0zeta_le (γ : ℝ) :
    Real.log (4 * M0zeta (2 * γ)) ≤ 9 * Real.log (|γ| + 2) := by
  have hx : (0 : ℝ) ≤ |γ| := abs_nonneg γ
  have h2γ : |2 * γ| = 2 * |γ| := by rw [abs_mul]; norm_num
  have hbound4 : 4 * M0zeta (2 * γ) ≤ 100 * (|γ| + 2) ^ 2 := by
    rw [M0zeta, h2γ]; nlinarith only [hx]
  have hM0pos : (0 : ℝ) < 4 * M0zeta (2 * γ) := by have := one_le_M0zeta (2 * γ); linarith
  have hlog2le : Real.log 2 ≤ Real.log (|γ| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlog100 : Real.log 100 ≤ 7 * Real.log (|γ| + 2) := by
    have h128 : Real.log 100 ≤ 7 * Real.log 2 := by
      rw [show (7 : ℝ) * Real.log 2 = Real.log (2 ^ (7 : ℕ)) by rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  calc Real.log (4 * M0zeta (2 * γ)) ≤ Real.log (100 * (|γ| + 2) ^ 2) :=
        Real.log_le_log hM0pos hbound4
    _ = Real.log 100 + 2 * Real.log (|γ| + 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 9 * Real.log (|γ| + 2) := by linarith [hlog100]

/-- **The sphere growth bound for `Zc`.** On the sphere `|z − (2+t₀i)| = R` with `R ≤ 7/4`
(so `Re z ≥ 1/4`), `‖Zc z‖ ≤ M₀ζ(t₀)`; from `Zc_growth`. -/
lemma Zc_sphere_bound (t₀ : ℝ) {R : ℝ} (hR : R ≤ 7 / 4) {z : ℂ}
    (hz : ‖z - (2 + (t₀ : ℂ) * I)‖ = R) : ‖Zc z‖ ≤ M0zeta t₀ := by
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  have hcre : c.re = 2 := by rw [hc]; simp
  have hzc_re : (2 : ℝ) - R ≤ z.re := by
    have h := Complex.abs_re_le_norm (z - c)
    rw [Complex.sub_re, hcre, hz] at h
    have := abs_le.mp h; linarith [this.1]
  have hre_pos : 0 < z.re := by linarith [hR]
  have hcnorm : ‖c‖ ≤ 2 + |t₀| := by
    rw [hc]
    calc ‖(2 : ℂ) + (t₀ : ℂ) * I‖ ≤ ‖(2 : ℂ)‖ + ‖(t₀ : ℂ) * I‖ := norm_add_le _ _
      _ = 2 + |t₀| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have hznorm : ‖z‖ ≤ 15 / 4 + |t₀| := by
    calc ‖z‖ = ‖c + (z - c)‖ := by ring_nf
      _ ≤ ‖c‖ + ‖z - c‖ := norm_add_le _ _
      _ ≤ (2 + |t₀|) + R := by rw [hz]; linarith [hcnorm]
      _ ≤ 15 / 4 + |t₀| := by linarith [hR]

  have zg := Ingham.quarter_growth z (by linarith)
  have vv := mul_le_mul hznorm (show 1+(‖z‖+1)*4≤5*(19/4+|t₀|) by linarith [abs_nonneg t₀])
    (by positivity : 0≤1+(‖z‖+1)*4) (by positivity)
  dsimp [M0zeta]; nlinarith
theorem neg_re_logDeriv_le {L : ℂ → ℂ} {Z : Finset ℂ} {m : ℂ → ℕ} {s : ℂ} {B : ℝ}
    (hbound : ‖logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ B) :
    (-(logDeriv L s)).re ≤ B - ∑ ρ ∈ Z, (m ρ : ℝ) * (1 / (s - ρ)).re := by
  set w : ℂ := logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) with hw
  have hre : -B ≤ w.re := by
    have h2 : |w.re| ≤ B := le_trans (Complex.abs_re_le_norm w) hbound
    linarith [abs_le.mp h2]
  have hsum_re : (∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)).re = ∑ ρ ∈ Z, (m ρ : ℝ) * (1 / (s - ρ)).re := by
    rw [Complex.re_sum]
    apply Finset.sum_congr rfl
    intro ρ _
    rw [show (m ρ : ℂ) / (s - ρ) = (m ρ : ℂ) * (1 / (s - ρ)) by ring, Complex.mul_re]
    simp [Complex.natCast_re, Complex.natCast_im]
  have hwre : w.re = (logDeriv L s).re - (∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)).re := by
    rw [hw, Complex.sub_re]
  rw [hwre, hsum_re] at hre
  rw [Complex.neg_re]
  linarith
lemma term_re_nonneg {Z : Finset ℂ} (m : ℂ → ℕ) {s : ℂ}
    (hpos : ∀ ρ' ∈ Z, 0 < (s - ρ').re) :
    ∀ ρ' ∈ Z, 0 ≤ (m ρ' : ℝ) * (1 / (s - ρ')).re := by
  intro ρ' hρ'
  refine mul_nonneg (by positivity) ?_
  rw [one_div, Complex.inv_re]
  exact div_nonneg (hpos ρ' hρ').le (Complex.normSq_nonneg _)

/-! ## 5. The numeric extraction (`σ = 1 + dd/L`, `dd = 1/(2C)`) -/

/-- The final Davenport algebra. With `σ = 1 + dd/L` and `C·dd = 1/2`, the 3-4-1 output
`4/(σ−β) ≤ 3/(σ−1) + C·L` forces `1 − β ≥ dd/(7L)`. (Cross-multiply, use `L·(σ−1) = dd`, and
`4B ≤ (7/2)(B+u)` with `B = σ−1`, `u = 1−β`.) -/
lemma zero_free_extraction {Lq β C dd : ℝ}
    (hL : 0 < Lq) (hdd : 0 < dd) (hCdd : C * dd = 1 / 2) (hβ : β < 1)
    (hchain : 4 / (dd / Lq + (1 - β)) ≤ 3 / (dd / Lq) + C * Lq) :
    dd / (7 * Lq) ≤ 1 - β := by
  set B : ℝ := dd / Lq with hBdef
  have hBpos : 0 < B := div_pos hdd hL
  have hBne : B ≠ 0 := ne_of_gt hBpos
  set u : ℝ := 1 - β with hudef
  have hupos : 0 < u := by rw [hudef]; linarith
  have hBupos : 0 < B + u := by linarith
  have hLB : Lq * B = dd := by rw [hBdef]; field_simp
  have hrw : 3 / B + C * Lq = (3 + C * Lq * B) / B := by field_simp
  rw [hrw, div_le_div_iff₀ hBupos hBpos] at hchain
  have hCLB : C * Lq * B = 1 / 2 := by rw [mul_assoc, hLB]; exact hCdd
  rw [hCLB] at hchain
  have hfin : B ≤ 7 * u := by linarith only [hchain]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < 7 * Lq)]
  rw [hBdef, div_le_iff₀ hL] at hfin
  linarith only [hfin]

/-! ## 6. The two `−Re(L'/L)` bounds from the S2 endpoint -/
theorem zeta_neg_re_logDeriv_le {σ γ : ℝ} (h1 : 1 < σ) (h2 : σ ≤ 2) :
    (-logDeriv riemannZeta ((σ : ℂ) + 2 * (γ : ℂ) * I)).re
      ≤ (1 / (((σ : ℂ) + 2 * (γ : ℂ) * I) - 1)).re + 1080 * Real.log (|γ| + 2) := by
  set t₀ : ℝ := 2 * γ with ht₀
  set s : ℂ := (σ : ℂ) + 2 * (γ : ℂ) * I with hs
  set c : ℂ := 2 + (t₀ : ℂ) * I with hc
  have hsceq : s = (σ : ℂ) + (t₀ : ℂ) * I := by rw [hs, ht₀]; push_cast; ring
  have hsre : s.re = σ := by
    rw [hsceq]; simp [Complex.add_re, Complex.mul_re]
  have hσC : (1 : ℝ) < s.re := by rw [hsre]; exact h1
  have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hσC; norm_num at hσC
  have hζs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (le_of_lt hσC)
  -- pole split
  have hsplit := neg_logDeriv_zeta_split hs_ne1 hζs
  -- the entire-`Zc` numeric via the generic pipeline
  have hsphere74 : ∀ z ∈ sphere c (7 / 4), ‖Zc z‖ ≤ M0zeta t₀ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz
    exact Zc_sphere_bound t₀ (le_refl _) hz
  have hsphere32 : ∀ z ∈ sphere c (3 / 2), ‖Zc z‖ ≤ M0zeta t₀ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz
    exact Zc_sphere_bound t₀ (by norm_num) hz
  obtain ⟨Z, m, h, -, hmemb, -, -, -, -, hnum⟩ :=
    entire_norm_logDeriv_sub_sum' Zc_differentiable (one_le_M0zeta t₀) (Zc_center_lower t₀)
      hsphere74 hsphere32
  -- evaluate the numeric bound at `s`
  have hscnorm : ‖s - c‖ ≤ 23 / 20 := by
    have hsub : s - c = ((σ - 2 : ℝ) : ℂ) := by rw [hsceq, hc]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
    linarith
  have hZcs : Zc s ≠ 0 := by
    rw [Zc_eq_of_ne hs_ne1]
    exact mul_ne_zero (sub_ne_zero.mpr hs_ne1) hζs
  have hbound := hnum s hscnorm hZcs
  -- drop the (nonnegative) partial-fraction zero terms: zeros of `Zc` have `Re < 1 < σ`
  have hdrop : 0 ≤ ∑ ρ ∈ Z, (m ρ : ℝ) * (1 / (s - ρ)).re := by
    refine Finset.sum_nonneg (fun ρ hρ => ?_)
    have hρ0 : Zc ρ = 0 := (hmemb ρ hρ).2
    have hρ1 : ρ ≠ 1 := fun h => by rw [h, Zc_one] at hρ0; exact one_ne_zero hρ0
    have hζρ : riemannZeta ρ = 0 := by
      rw [Zc_eq_of_ne hρ1] at hρ0
      exact (mul_eq_zero.mp hρ0).resolve_left (sub_ne_zero.mpr hρ1)
    have hρre : ρ.re < 1 := by
      by_contra hcn; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hcn) hζρ
    refine mul_nonneg (by positivity) ?_
    rw [one_div, Complex.inv_re]
    refine div_nonneg ?_ (Complex.normSq_nonneg _)
    rw [Complex.sub_re]; linarith [hσC, hρre]
  have hZcnum : (-logDeriv Zc s).re ≤ 120 * Real.log (4 * M0zeta t₀) := by
    have h := neg_re_logDeriv_le hbound
    linarith [h, hdrop]
  -- collapse `120·log(4M₀ζ(2γ)) ≤ 1080·log(|γ|+2)`
  have hlog : 120 * Real.log (4 * M0zeta t₀) ≤ 1080 * Real.log (|γ| + 2) := by
    have := log_4M0zeta_le γ; rw [ht₀]
    linarith only [this]
  -- assemble
  rw [hsplit]
  linarith [hZcnum, hlog]
lemma mem_zeros_of_factorization_gen {F h : ℂ → ℂ} {c : ℂ} {r : ℝ} {Z : Finset ℂ} {m : ℂ → ℕ}
    (hne_h : ∀ z ∈ ball c r, h z ≠ 0)
    (hEqOn : Set.EqOn F (fun z => (∏ ρ' ∈ Z, (z - ρ') ^ (m ρ')) * h z) (ball c r))
    {ρ : ℂ} (hρball : ρ ∈ ball c r) (hρ0 : F ρ = 0) :
    ρ ∈ Z ∧ 1 ≤ m ρ := by
  have hval : F ρ = (∏ ρ' ∈ Z, (ρ - ρ') ^ (m ρ')) * h ρ := hEqOn hρball
  rw [hρ0] at hval
  have hhρ : h ρ ≠ 0 := hne_h ρ hρball
  have hP0 : (∏ ρ' ∈ Z, (ρ - ρ') ^ (m ρ')) = 0 :=
    (mul_eq_zero.mp hval.symm).resolve_right hhρ
  rw [Finset.prod_eq_zero_iff] at hP0
  obtain ⟨ρ', hρ'Z, hpow⟩ := hP0
  rw [pow_eq_zero_iff'] at hpow
  obtain ⟨hsub, hm⟩ := hpow
  have hρeq : ρ = ρ' := by rwa [sub_eq_zero] at hsub
  subst hρeq
  exact ⟨hρ'Z, Nat.one_le_iff_ne_zero.mpr hm⟩

/-! ## 2. The `O(log)` collapse of the ζ growth quantity at height `t₀` -/

/-- `log(4·M₀ζ(t₀)) ≤ 9·log(|t₀|+2)` — the `t₀`-diagonal collapse (`4 M₀ζ(t₀) ≤ 100(|t₀|+2)²`,
`log 100 ≤ 7 log 2 ≤ 7 log(|t₀|+2)`). Companion to `log_4M0zeta_le` (the `2γ` instance). -/
lemma log_4M0zeta_le_self (t₀ : ℝ) :
    Real.log (4 * M0zeta t₀) ≤ 9 * Real.log (|t₀| + 2) := by
  have hx : (0 : ℝ) ≤ |t₀| := abs_nonneg t₀
  have hbound4 : 4 * M0zeta t₀ ≤ 100 * (|t₀| + 2) ^ 2 := by rw [M0zeta]; nlinarith [hx]
  have hM0pos : (0 : ℝ) < 4 * M0zeta t₀ := by have := one_le_M0zeta t₀; linarith
  have hlog2le : Real.log 2 ≤ Real.log (|t₀| + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlog100 : Real.log 100 ≤ 7 * Real.log (|t₀| + 2) := by
    have h128 : Real.log 100 ≤ 7 * Real.log 2 := by
      rw [show (7 : ℝ) * Real.log 2 = Real.log (2 ^ (7 : ℕ)) by rw [Real.log_pow]; push_cast; ring]
      exact Real.log_le_log (by norm_num) (by norm_num)
    linarith
  calc Real.log (4 * M0zeta t₀) ≤ Real.log (100 * (|t₀| + 2) ^ 2) :=
        Real.log_le_log hM0pos hbound4
    _ = Real.log 100 + 2 * Real.log (|t₀| + 2) := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
    _ ≤ 9 * Real.log (|t₀| + 2) := by linarith [hlog100]

/-! ## 3. The keep-one ζ log-derivative bound at `s = σ + iγ` -/

/-- **The retained-zero ζ bound.** For a zero `ρ` of `ζ` with `1/2 < Re ρ < 1` and `1 < σ < 2`,
at `s = σ + i·Im ρ` the zero `ρ` lies in the `Zc` partial-fraction set, so its positive term
`1/(σ − Re ρ)` is retained:
`Re(−ζ'/ζ(s)) ≤ Re(1/(s−1)) + 1080·log(|Im ρ|+2) − 1/(σ − Re ρ)`.
The mirror of `neg_reLogDeriv_le_keep` for `ζ` via the pole split `−ζ'/ζ = 1/(s−1) − Zc'/Zc`. -/
theorem zeta_neg_re_logDeriv_le_keep {ρ : ℂ} (hρ0 : riemannZeta ρ = 0)
    (hβlt : 1 / 2 < ρ.re) (hβ1 : ρ.re < 1) {σ : ℝ} (h1 : 1 < σ) (h2 : σ < 2) :
    (-logDeriv riemannZeta ((σ : ℂ) + (ρ.im : ℂ) * I)).re
      ≤ (1 / (((σ : ℂ) + (ρ.im : ℂ) * I) - 1)).re + 1080 * Real.log (|ρ.im| + 2)
        - 1 / (σ - ρ.re) := by
  set γ : ℝ := ρ.im with hγ
  set s : ℂ := (σ : ℂ) + (γ : ℂ) * I with hs
  set c : ℂ := 2 + (γ : ℂ) * I with hc
  have hsre : s.re = σ := by rw [hs]; simp [Complex.add_re, Complex.mul_re]
  have hσC : (1 : ℝ) < s.re := by rw [hsre]; exact h1
  have hs_ne1 : s ≠ 1 := fun h => by rw [h, Complex.one_re] at hσC; norm_num at hσC
  have hζs : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (le_of_lt hσC)
  have hsplit := neg_logDeriv_zeta_split hs_ne1 hζs
  have hsphere74 : ∀ z ∈ sphere c (7 / 4), ‖Zc z‖ ≤ M0zeta γ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz; exact Zc_sphere_bound γ (le_refl _) hz
  have hsphere32 : ∀ z ∈ sphere c (3 / 2), ‖Zc z‖ ≤ M0zeta γ := by
    intro z hz; rw [mem_sphere, dist_eq_norm] at hz; exact Zc_sphere_bound γ (by norm_num) hz
  obtain ⟨Z, m, h, -, hmemb, -, hne_h, hEqOn, -, hnum⟩ :=
    entire_norm_logDeriv_sub_sum' Zc_differentiable (one_le_M0zeta γ) (Zc_center_lower γ)
      hsphere74 hsphere32
  have hscnorm : ‖s - c‖ ≤ 23 / 20 := by
    have hsub : s - c = ((σ - 2 : ℝ) : ℂ) := by rw [hs, hc]; push_cast; ring
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : σ - 2 ≤ 0)]
    linarith
  have hZcs : Zc s ≠ 0 := by
    rw [Zc_eq_of_ne hs_ne1]; exact mul_ne_zero (sub_ne_zero.mpr hs_ne1) hζs
  have hre := neg_re_logDeriv_le (hnum s hscnorm hZcs)
  -- `ρ` is a zero of `Zc` inside the ball
  have hρ1 : ρ ≠ 1 := fun h => by rw [h, Complex.one_re] at hβ1; norm_num at hβ1
  have hZcρ : Zc ρ = 0 := by rw [Zc_eq_of_ne hρ1, hρ0, mul_zero]
  have hρball : ρ ∈ ball c (3 / 2) := by
    rw [mem_ball, dist_eq_norm]
    have hsub : ρ - c = ((ρ.re - 2 : ℝ) : ℂ) := by
      rw [hc, hγ]; apply Complex.ext <;>
        simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith : ρ.re - 2 ≤ 0)]
    linarith
  obtain ⟨hρZ, hmρ⟩ := mem_zeros_of_factorization_gen hne_h hEqOn hρball hZcρ
  have hpos : ∀ ρ' ∈ Z, 0 < (s - ρ').re := by
    intro ρ' hρ'
    have hρ'0 : Zc ρ' = 0 := (hmemb ρ' hρ').2
    have hρ'1 : ρ' ≠ 1 := fun h => by rw [h, Zc_one] at hρ'0; exact one_ne_zero hρ'0
    have hζρ' : riemannZeta ρ' = 0 := by
      rw [Zc_eq_of_ne hρ'1] at hρ'0
      exact (mul_eq_zero.mp hρ'0).resolve_left (sub_ne_zero.mpr hρ'1)
    have hlt : ρ'.re < 1 := by
      by_contra hcn; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hcn) hζρ'
    rw [Complex.sub_re]; linarith [hσC]
  have hsρ : s - ρ = ((σ - ρ.re : ℝ) : ℂ) := by
    rw [hs, hγ]; apply Complex.ext <;>
      simp [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im]
  have hσρpos : 0 < σ - ρ.re := by linarith
  have hterm_re : (1 / (s - ρ)).re = 1 / (σ - ρ.re) := by
    rw [hsρ, show (1 : ℂ) / ((σ - ρ.re : ℝ) : ℂ) = (((1 / (σ - ρ.re)) : ℝ) : ℂ) by push_cast; ring,
      Complex.ofReal_re]
  have hsingle : (m ρ : ℝ) * (1 / (s - ρ)).re ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re :=
    Finset.single_le_sum (term_re_nonneg m hpos) hρZ
  have hlow : 1 / (σ - ρ.re) ≤ ∑ ρ' ∈ Z, (m ρ' : ℝ) * (1 / (s - ρ')).re := by
    have hm1 : (1 : ℝ) ≤ (m ρ : ℝ) := by exact_mod_cast hmρ
    have hnn : (0 : ℝ) ≤ 1 / (σ - ρ.re) := by positivity
    have h3 : 1 / (σ - ρ.re) ≤ (m ρ : ℝ) * (1 / (s - ρ)).re := by rw [hterm_re]; nlinarith
    linarith [h3, hsingle]
  have hcollapse : 120 * Real.log (4 * M0zeta γ) ≤ 1080 * Real.log (|γ| + 2) := by
    linarith [log_4M0zeta_le_self γ]
  rw [hsplit]
  linarith [hre, hlow, hcollapse]

end ShortPrimes.ClassicalRegion

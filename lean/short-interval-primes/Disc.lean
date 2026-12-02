/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import Mathlib
-- Adapted from Salt.SW. The disc factorization also returns its Jensen count.
namespace ShortPrimes.Disc
open Complex Metric MeromorphicOn Function Set Filter
open scoped Topology
theorem norm_deriv_le_of_re_le {g : ℂ → ℂ} {M R ρ s : ℝ} {w : ℂ}
    (hM : 0 < M) (hdiff : DifferentiableOn ℂ g (ball 0 R))
    (hg0 : g 0 = 0) (hgM : ∀ z ∈ ball (0 : ℂ) R, (g z).re ≤ M)
    (hs : 0 < s) (hw : ‖w‖ ≤ ρ) (hlt : ρ + s < R) :
    ‖deriv g w‖ ≤ 2 * M * (ρ + s) / (s * (R - ρ - s)) := by
  have hρ : 0 ≤ ρ := le_trans (norm_nonneg w) hw
  have hRpos : 0 < R := by linarith
  have hmaps : Set.MapsTo g (ball (0 : ℂ) R) {z | z.re ≤ M} := fun z hz => hgM z hz
  -- the circle of radius `s` about `w` stays inside `‖z‖ < R`
  have hsub : closedBall w s ⊆ ball (0 : ℂ) R := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    rw [mem_ball, dist_zero_right]
    have h1 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
      have := norm_add_le w (z - w); rwa [show w + (z - w) = z by ring] at this
    linarith
  have hdcc : DiffContOnCl ℂ g (ball w s) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball w hs.ne']
    exact hdiff.mono hsub
  -- boundary bound via Borel–Carathéodory
  have hC : ∀ z ∈ sphere w s, ‖g z‖ ≤ 2 * M * (ρ + s) / (R - ρ - s) := by
    intro z hz
    rw [mem_sphere, dist_eq_norm] at hz
    have hzball : z ∈ ball (0 : ℂ) R :=
      hsub (by rw [mem_closedBall, dist_eq_norm]; exact le_of_eq hz)
    have hbc := Complex.borelCaratheodory_zero hM hdiff hmaps hRpos hzball hg0
    have hznorm : ‖z‖ ≤ ρ + s := by
      have h1 : ‖z‖ ≤ ‖w‖ + ‖z - w‖ := by
        have := norm_add_le w (z - w); rwa [show w + (z - w) = z by ring] at this
      linarith
    have hzlt : ‖z‖ < R := by rw [mem_ball, dist_zero_right] at hzball; exact hzball
    have hd1 : (0 : ℝ) < R - ‖z‖ := by linarith
    have hd2 : (0 : ℝ) < R - ρ - s := by linarith
    calc ‖g z‖ ≤ 2 * M * ‖z‖ / (R - ‖z‖) := hbc
      _ ≤ 2 * M * (ρ + s) / (R - ρ - s) := by
          rw [div_le_div_iff₀ hd1 hd2]
          have hprod : (0 : ℝ) ≤ 2 * M * R * (ρ + s - ‖z‖) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hM.le) hRpos.le) (by linarith)
          linarith only [hprod]
  -- Cauchy estimate at `w`
  have hfin := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hs hdcc hC
  calc ‖deriv g w‖ ≤ 2 * M * (ρ + s) / (R - ρ - s) / s := hfin
    _ = 2 * M * (ρ + s) / (s * (R - ρ - s)) := by rw [div_div, mul_comm (R - ρ - s) s]
lemma logDeriv_prod_pow (Z : Finset ℂ) (m : ℂ → ℕ) {s : ℂ} (hs : ∀ ρ ∈ Z, s ≠ ρ) :
    logDeriv (fun z => ∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) s = ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) := by
  rw [logDeriv_fun_prod]
  · apply Finset.sum_congr rfl
    intro ρ _
    have hd : DifferentiableAt ℂ (fun z : ℂ => z - ρ) s := by fun_prop
    rw [logDeriv_fun_pow hd]
    have hid : logDeriv (fun z : ℂ => z - ρ) s = 1 / (s - ρ) := by
      rw [logDeriv_apply, deriv_sub_const]; simp
    rw [hid]; ring
  · intro ρ hρ
    exact pow_ne_zero _ (sub_ne_zero.mpr (hs ρ hρ))
  · intro ρ _
    fun_prop


noncomputable def reflectedFactor (c ρ : ℂ) : ℂ → ℂ :=
  fun z => ((9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c)) / ((3 : ℂ) / 2)

/-- The reflected factor is affine, with derivative `−conj(ρ−c)/R`. -/
lemma hasDerivAt_reflectedFactor (c ρ z : ℂ) :
    HasDerivAt (reflectedFactor c ρ) (-(starRingEnd ℂ) (ρ - c) / ((3 : ℂ) / 2)) z := by
  have h1 : HasDerivAt (fun z : ℂ => (starRingEnd ℂ) (ρ - c) * (z - c))
      ((starRingEnd ℂ) (ρ - c)) z := by
    simpa only [mul_one, id_eq] using
      ((hasDerivAt_id z).sub_const c).const_mul ((starRingEnd ℂ) (ρ - c))
  have h2 : HasDerivAt (fun z : ℂ => (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c))
      (-(starRingEnd ℂ) (ρ - c)) z := h1.const_sub ((9 : ℂ) / 4)
  exact h2.div_const ((3 : ℂ) / 2)

/-- The reflected factor is non-vanishing on the disk (both `ρ` and `z` inside radius `R`). -/
lemma reflectedFactor_ne_zero {c ρ z : ℂ} (hρ : ‖ρ - c‖ < 3 / 2) (hz : ‖z - c‖ < 3 / 2) :
    reflectedFactor c ρ z ≠ 0 := by
  rw [reflectedFactor, div_ne_zero_iff]
  refine ⟨fun hnum => ?_, by norm_num⟩
  have heq : ((9 : ℂ) / 4) = (starRingEnd ℂ) (ρ - c) * (z - c) := sub_eq_zero.mp hnum
  have hlt : ‖(starRingEnd ℂ) (ρ - c) * (z - c)‖ < 9 / 4 := by
    rw [norm_mul, Complex.norm_conj]
    nlinarith only [hρ, hz, norm_nonneg (z - c)]
  rw [← heq] at hlt
  have hn : ‖(9 : ℂ) / 4‖ = 9 / 4 := by norm_num
  rw [hn] at hlt; linarith

/-- Per-factor logarithmic-derivative bound: `‖logDeriv (reflectedFactor c ρ) s‖ ≤ 20/7`
for `‖ρ−c‖ < R` and `‖s−c‖ ≤ 23/20` — this is `1/(R − ρ)` with `R = 3/2`, `ρ = 23/20`, the
reflected-pole correction per unit multiplicity. -/
lemma norm_logDeriv_reflectedFactor_le {c ρ s : ℂ} (hρ : ‖ρ - c‖ < 3 / 2) (hs : ‖s - c‖ ≤ 23 / 20) :
    ‖logDeriv (reflectedFactor c ρ) s‖ ≤ 20 / 7 := by
  have hval : logDeriv (reflectedFactor c ρ) s
      = -(starRingEnd ℂ) (ρ - c) / ((9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (s - c)) := by
    rw [logDeriv_apply, (hasDerivAt_reflectedFactor c ρ s).deriv]
    rw [show reflectedFactor c ρ s
        = ((9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (s - c)) / ((3 : ℂ) / 2) from rfl]
    rw [div_div_div_cancel_right₀ (by norm_num : ((3 : ℂ) / 2) ≠ 0)]
  rw [hval, norm_div, norm_neg, Complex.norm_conj]
  have hden : (21 : ℝ) / 40 ≤ ‖(9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (s - c)‖ := by
    have h1 : ‖(starRingEnd ℂ) (ρ - c) * (s - c)‖ ≤ 69 / 40 := by
      rw [norm_mul, Complex.norm_conj]
      nlinarith only [hρ, hs, norm_nonneg (s - c)]
    have h2 := norm_sub_norm_le ((9 : ℂ) / 4) ((starRingEnd ℂ) (ρ - c) * (s - c))
    have h3 : ‖(9 : ℂ) / 4‖ = 9 / 4 := by norm_num
    rw [h3] at h2; linarith
  have hdenpos : (0 : ℝ) < ‖(9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (s - c)‖ := by linarith
  rw [div_le_iff₀ hdenpos]
  linarith only [hden, hρ]

/-- Logarithmic derivative of the reflected Blaschke product `∏_{ρ∈Z} (reflectedFactor c ρ)^{m_ρ}`
at `s`, as the multiplicity-weighted sum of per-factor logarithmic derivatives. -/
lemma logDeriv_reflected_prod (Z : Finset ℂ) (m : ℂ → ℕ) (c : ℂ) {s : ℂ}
    (hs : ∀ ρ ∈ Z, reflectedFactor c ρ s ≠ 0) :
    logDeriv (fun z => ∏ ρ ∈ Z, (reflectedFactor c ρ z) ^ (m ρ)) s
      = ∑ ρ ∈ Z, (m ρ : ℂ) * logDeriv (reflectedFactor c ρ) s := by
  rw [logDeriv_fun_prod]
  · apply Finset.sum_congr rfl
    intro ρ _
    rw [logDeriv_fun_pow (hasDerivAt_reflectedFactor c ρ s).differentiableAt]
  · intro ρ hρ
    exact pow_ne_zero _ (hs ρ hρ)
  · intro ρ _
    exact ((hasDerivAt_reflectedFactor c ρ s).differentiableAt).pow _

/-! ## 2. The abstract Landau numeric bound (Borel–Carathéodory + reflected poles) -/

/-- **The abstract Landau numeric.** Given a `LFunction_partialFraction`-shaped factorization
`L = (∏_{ρ∈Z}(·−ρ)^{m_ρ})·h` on `ball c (3/2)` with the invariants (`hLc`: `‖L c‖ ≥ 1/4`;
`hmemZ`: zeros inside; `hcount`: the Jensen zero count `∑ m_ρ ≤ log(4M₀)/log(7/6)`; `hana_h`,
`hne_h`, `hEqOn`, `hident`), **and** the single analytic input `hsup` (the Blaschke maximum-modulus
sup bound `‖g‖ ≤ M₀` on the normalized factor `g = h·∏ reflectedFactor^m`), the numeric bound
`‖L'/L(s) − ∑_ρ m_ρ/(s−ρ)‖ ≤ 120·log(4 M₀)` holds for `‖s−c‖ ≤ 23/20` with `L s ≠ 0`.

The Borel–Carathéodory application (via the analytic logarithm of `g`, built from `HasPrimitives`
+ `logDeriv_eqOn_iff`) contributes `100·log(4M₀)`; the reflected-pole Blaschke correction
contributes `20·log(4M₀)`. Only `hsup` is left unproven; see the module flag. -/
theorem norm_logDeriv_sub_sum_of_blaschke {L h : ℂ → ℂ} {c : ℂ} {M₀ : ℝ} {Z : Finset ℂ} {m : ℂ → ℕ}
    (hM₀ : 1 ≤ M₀)
    (hLc : (1 : ℝ) / 4 ≤ ‖L c‖)
    (hmemZ : ∀ ρ ∈ Z, ρ ∈ ball c (3 / 2))
    (hcount : (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6))
    (hana_h : AnalyticOnNhd ℂ h (ball c (3 / 2)))
    (hne_h : ∀ z ∈ ball c (3 / 2), h z ≠ 0)
    (hEqOn : Set.EqOn L (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z) (ball c (3 / 2)))
    (hident : ∀ s ∈ ball c (3 / 2), L s ≠ 0 →
      logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s)
    (hsup : ∀ z ∈ ball c (3 / 2),
      ‖h z * ∏ ρ ∈ Z, (reflectedFactor c ρ z) ^ (m ρ)‖ ≤ M₀)
    {s : ℂ} (hs : ‖s - c‖ ≤ 23 / 20) (hLs : L s ≠ 0) :
    ‖logDeriv L s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ 120 * Real.log (4 * M₀) := by
  set Q : ℂ → ℂ := fun z => ∏ ρ ∈ Z, (reflectedFactor c ρ z) ^ (m ρ) with hQdef
  set g : ℂ → ℂ := fun z => h z * Q z with hgdef
  have hLM_nonneg : 0 ≤ Real.log (4 * M₀) := Real.log_nonneg (by linarith only [hM₀])
  have hLM_pos : 0 < Real.log (4 * M₀) := Real.log_pos (by linarith only [hM₀])
  have hsball : s ∈ ball c (3 / 2) := by rw [mem_ball, dist_eq_norm]; linarith
  have hcball : c ∈ ball c (3 / 2) := mem_ball_self (by norm_num)
  -- analyticity of `Q`, `g`
  have hrf_ana : ∀ ρ, AnalyticOnNhd ℂ (reflectedFactor c ρ) (ball c (3 / 2)) := by
    intro ρ
    have hden : AnalyticOnNhd ℂ (fun _ : ℂ => (3 : ℂ) / 2) (ball c (3 / 2)) := analyticOnNhd_const
    have hnum : AnalyticOnNhd ℂ (fun z : ℂ => (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c))
        (ball c (3 / 2)) :=
      analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))
    exact hnum.div hden (fun z _ => by norm_num)
  have hQ_ana : AnalyticOnNhd ℂ Q (ball c (3 / 2)) := by
    rw [hQdef]
    exact Finset.analyticOnNhd_fun_prod Z (fun ρ _ => (hrf_ana ρ).pow _)
  have hg_ana : AnalyticOnNhd ℂ g (ball c (3 / 2)) := hana_h.mul hQ_ana
  -- non-vanishing of `Q`, `g`
  have hrf_ne : ∀ ρ ∈ Z, ∀ z ∈ ball c (3 / 2), reflectedFactor c ρ z ≠ 0 := by
    intro ρ hρ z hz
    refine reflectedFactor_ne_zero ?_ ?_
    · have := hmemZ ρ hρ; rwa [mem_ball, dist_eq_norm] at this
    · rwa [mem_ball, dist_eq_norm] at hz
  have hQ_ne : ∀ z ∈ ball c (3 / 2), Q z ≠ 0 := by
    intro z hz
    rw [hQdef]
    exact Finset.prod_ne_zero_iff.mpr (fun ρ hρ => pow_ne_zero _ (hrf_ne ρ hρ z hz))
  have hg_ne : ∀ z ∈ ball c (3 / 2), g z ≠ 0 := fun z hz => mul_ne_zero (hne_h z hz) (hQ_ne z hz)
  have hgc_ne : g c ≠ 0 := hg_ne c hcball
  -- `‖g c‖ ≥ 1/4`
  have hgc_lb : (1 : ℝ) / 4 ≤ ‖g c‖ := by
    have hLcfact : L c = (∏ ρ ∈ Z, (c - ρ) ^ (m ρ)) * h c := hEqOn hcball
    set Pc : ℂ := ∏ ρ ∈ Z, (c - ρ) ^ (m ρ) with hPc
    have hQc_val : Q c = ∏ ρ ∈ Z, ((3 : ℂ) / 2) ^ (m ρ) := by
      rw [hQdef]; apply Finset.prod_congr rfl; intro ρ _
      rw [show reflectedFactor c ρ c = (3 : ℂ) / 2 by
        rw [reflectedFactor, sub_self, mul_zero, sub_zero]; norm_num]
    have hnormQc : ‖Q c‖ = ∏ ρ ∈ Z, (3 / 2 : ℝ) ^ (m ρ) := by
      rw [hQc_val, norm_prod]; apply Finset.prod_congr rfl; intro ρ _; rw [norm_pow]; norm_num
    have hnormPc_le : ‖Pc‖ ≤ ∏ ρ ∈ Z, (3 / 2 : ℝ) ^ (m ρ) := by
      rw [hPc, norm_prod]
      apply Finset.prod_le_prod₀ (fun ρ _ => norm_nonneg _)
      intro ρ hρ
      rw [norm_pow]
      have hb : ‖c - ρ‖ ≤ 3 / 2 := by
        have := hmemZ ρ hρ; rw [mem_ball, dist_eq_norm] at this
        rw [norm_sub_rev]; linarith
      gcongr
    have hgcPc : g c * Pc = Q c * L c := by rw [hgdef, hLcfact, hPc]; ring
    have hPc_ne : Pc ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hLcfact
      rw [hLcfact, norm_zero] at hLc
      linarith
    have hnorms : ‖g c‖ * ‖Pc‖ = ‖Q c‖ * ‖L c‖ := by rw [← norm_mul, ← norm_mul, hgcPc]
    have hPcpos : 0 < ‖Pc‖ := norm_pos_iff.mpr hPc_ne
    have hfinal : ‖Pc‖ * ‖L c‖ ≤ ‖g c‖ * ‖Pc‖ := by
      rw [hnorms, hnormQc]
      exact mul_le_mul_of_nonneg_right hnormPc_le (norm_nonneg _)
    have hle : ‖L c‖ ≤ ‖g c‖ := by
      have h' : ‖L c‖ * ‖Pc‖ ≤ ‖g c‖ * ‖Pc‖ := by rw [mul_comm ‖L c‖ ‖Pc‖]; exact hfinal
      exact le_of_mul_le_mul_right h' hPcpos
    linarith
  -- `logDeriv g` differentiable on the ball
  have hlogg_diff : DifferentiableOn ℂ (logDeriv g) (ball c (3 / 2)) := by
    have hderiv_ana : AnalyticOnNhd ℂ (deriv g) (ball c (3 / 2)) := hg_ana.deriv
    have hdiv : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball c (3 / 2)) :=
      hderiv_ana.differentiableOn.div hg_ana.differentiableOn hg_ne
    have heq : logDeriv g = fun z => deriv g z / g z := by funext z; exact logDeriv_apply g z
    rw [heq]; exact hdiv
  -- the analytic logarithm `G` of `g`
  obtain ⟨G, hGc, hGderiv⟩ := (hlogg_diff.isExactOn_ball).with_val_at c 0
  have hg_diffOn : DifferentiableOn ℂ g (ball c (3 / 2)) := hg_ana.differentiableOn
  have hψ_diff : DifferentiableOn ℂ (fun z => Complex.exp (G z)) (ball c (3 / 2)) :=
    fun z hz => ((hGderiv z hz).cexp).differentiableAt.differentiableWithinAt
  have hψ_ne : ∀ z ∈ ball c (3 / 2), Complex.exp (G z) ≠ 0 := fun z _ => Complex.exp_ne_zero _
  have hlogEq : Set.EqOn (logDeriv (fun z => Complex.exp (G z))) (logDeriv g) (ball c (3 / 2)) := by
    intro z hz
    have hd : HasDerivAt (fun w => Complex.exp (G w)) (Complex.exp (G z) * logDeriv g z) z :=
      (hGderiv z hz).cexp
    rw [logDeriv_apply, hd.deriv]
    change Complex.exp (G z) * logDeriv g z / Complex.exp (G z) = logDeriv g z
    rw [mul_comm, mul_div_assoc, div_self (Complex.exp_ne_zero (G z)), mul_one]
  obtain ⟨z₀, hz₀ne, hz₀eq⟩ :=
    (logDeriv_eqOn_iff hψ_diff hg_diffOn isOpen_ball (convex_ball c (3 / 2)).isPreconnected
      hg_ne hψ_ne).mp hlogEq
  have hzeq : (1 : ℂ) = z₀ * g c := by
    have h := hz₀eq hcball
    simpa [Pi.smul_apply, smul_eq_mul, hGc, Complex.exp_zero] using h
  have hz₀norm : ‖z₀‖ = ‖g c‖⁻¹ := by
    have h1 : ‖z₀‖ * ‖g c‖ = 1 := by rw [← norm_mul, ← hzeq, norm_one]
    rw [inv_eq_one_div, eq_div_iff (norm_ne_zero_iff.mpr hgc_ne)]
    exact h1
  have hRe : ∀ z ∈ ball c (3 / 2), (G z).re = Real.log (‖g z‖ / ‖g c‖) := by
    intro z hz
    have h1 : Complex.exp (G z) = z₀ * g z := by
      have := hz₀eq hz; simpa [Pi.smul_apply, smul_eq_mul] using this
    have h2 : Real.exp ((G z).re) = ‖g z‖ / ‖g c‖ := by
      have h3 := congrArg norm h1
      rw [Complex.norm_exp, norm_mul, hz₀norm] at h3
      rw [h3]; ring
    rw [← Real.log_exp ((G z).re), h2]
  -- shift to `0`-centered `G̃` for Borel–Carathéodory
  have hmap : ∀ ζ ∈ ball (0 : ℂ) (3 / 2), c + ζ ∈ ball c (3 / 2) := by
    intro ζ hζ; rw [mem_ball_zero_iff] at hζ; rw [mem_ball, dist_eq_norm]
    simpa [add_sub_cancel_left] using hζ
  have hgt0 : (fun ζ => G (c + ζ)) 0 = 0 := by simpa using hGc
  have hgt_diff : DifferentiableOn ℂ (fun ζ => G (c + ζ)) (ball (0 : ℂ) (3 / 2)) := by
    intro ζ hζ
    exact ((hGderiv (c + ζ) (hmap ζ hζ)).comp_const_add c ζ).differentiableAt.differentiableWithinAt
  have hgtM : ∀ ζ ∈ ball (0 : ℂ) (3 / 2), (G (c + ζ)).re ≤ Real.log (4 * M₀) := by
    intro ζ hζ
    have hcζ := hmap ζ hζ
    have hgcpos : (0 : ℝ) < ‖g c‖ := norm_pos_iff.mpr hgc_ne
    rw [hRe (c + ζ) hcζ]
    apply Real.log_le_log (div_pos (norm_pos_iff.mpr (hg_ne (c + ζ) hcζ)) hgcpos)
    rw [div_le_iff₀ hgcpos]
    have h1 : ‖g (c + ζ)‖ ≤ M₀ := by
      have := hsup (c + ζ) hcζ; simpa [hgdef, hQdef] using this
    linarith only [h1, mul_nonneg
        (by linarith [hgc_lb] : (0 : ℝ) ≤ ‖g c‖ - 1 / 4)
        (by linarith [hM₀] : (0 : ℝ) ≤ M₀)]
  -- Borel–Carathéodory: `‖logDeriv g s‖ ≤ 100·log(4M₀)`
  have hsc_ball : s - c ∈ ball (0 : ℂ) (3 / 2) := by rw [mem_ball_zero_iff]; linarith
  have hbc := norm_deriv_le_of_re_le (M := Real.log (4 * M₀)) (R := 3 / 2) (ρ := 23 / 20)
    (s := 1 / 10) (w := s - c) hLM_pos hgt_diff hgt0 hgtM (by norm_num) hs (by norm_num)
  have hderiv_eq : deriv (fun ζ => G (c + ζ)) (s - c) = logDeriv g s := by
    have h : deriv (fun ζ => G (c + ζ)) (s - c) = deriv G (c + (s - c)) :=
      deriv_comp_const_add G c (s - c)
    rw [h, show c + (s - c) = s by ring, (hGderiv s hsball).deriv]
  rw [hderiv_eq] at hbc
  have hBC : ‖logDeriv g s‖ ≤ 100 * Real.log (4 * M₀) := by
    refine le_trans hbc (le_of_eq ?_)
    rw [div_eq_iff (by norm_num : ((1 : ℝ) / 10) * (3 / 2 - 23 / 20 - 1 / 10) ≠ 0)]
    ring
  -- reflected-pole bound: `‖logDeriv Q s‖ ≤ 20·log(4M₀)`
  have hlogQ : logDeriv Q s = ∑ ρ ∈ Z, (m ρ : ℂ) * logDeriv (reflectedFactor c ρ) s := by
    rw [hQdef]
    exact logDeriv_reflected_prod Z m c (fun ρ hρ => hrf_ne ρ hρ s hsball)
  have hlog76 : (1 : ℝ) / 7 ≤ Real.log (7 / 6) := by
    have h1 : Real.log (6 / 7) ≤ 6 / 7 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
    have h2 : Real.log (7 / 6) = -Real.log (6 / 7) := by
      rw [show (7 : ℝ) / 6 = (6 / 7)⁻¹ by norm_num, Real.log_inv]
    rw [h2]; linarith
  have hReflected : ‖logDeriv Q s‖ ≤ 20 * Real.log (4 * M₀) := by
    have hstep1 : ‖logDeriv Q s‖ ≤ ∑ ρ ∈ Z, (m ρ : ℝ) * (20 / 7) := by
      rw [hlogQ]
      refine le_trans (norm_sum_le _ _) ?_
      apply Finset.sum_le_sum
      intro ρ hρ
      rw [norm_mul, Complex.norm_natCast]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      exact norm_logDeriv_reflectedFactor_le (by
        have := hmemZ ρ hρ; rwa [mem_ball, dist_eq_norm] at this) hs
    have hstep2 : (∑ ρ ∈ Z, (m ρ : ℝ) * (20 / 7)) = (20 / 7) * (∑ ρ ∈ Z, (m ρ : ℝ)) := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro ρ _; ring
    rw [hstep2] at hstep1
    have hSum_le : (20 / 7) * (∑ ρ ∈ Z, (m ρ : ℝ))
        ≤ (20 / 7) * (Real.log (4 * M₀) / Real.log (7 / 6)) :=
      mul_le_mul_of_nonneg_left hcount (by norm_num)
    have hDiv_le : (20 / 7) * (Real.log (4 * M₀) / Real.log (7 / 6)) ≤ 20 * Real.log (4 * M₀) := by
      rw [mul_div_assoc']
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < Real.log (7 / 6))]
      nlinarith only [hLM_nonneg, hlog76]
    linarith
  -- assemble
  rw [hident s hsball hLs]
  have hsplit : logDeriv h s = logDeriv g s - logDeriv Q s := by
    have hmul : logDeriv g s = logDeriv h s + logDeriv Q s := by
      rw [hgdef]
      exact logDeriv_mul s (hne_h s hsball) (hQ_ne s hsball)
        (hana_h.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hsball))
        (hQ_ana.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hsball))
    rw [hmul]; ring
  rw [hsplit]
  calc ‖logDeriv g s - logDeriv Q s‖ ≤ ‖logDeriv g s‖ + ‖logDeriv Q s‖ := norm_sub_le _ _
    _ ≤ 100 * Real.log (4 * M₀) + 20 * Real.log (4 * M₀) := add_le_add hBC hReflected
    _ = 120 * Real.log (4 * M₀) := by ring
lemma norm_reflectedFactor_eq_on_sphere (c ρ : ℂ) {z : ℂ} (hz : ‖z - c‖ = 3 / 2) :
    ‖reflectedFactor c ρ z‖ = ‖z - ρ‖ := by
  have hns : (Complex.normSq (z - c) : ℂ) = 9 / 4 := by
    rw [Complex.normSq_eq_norm_sq, hz]; push_cast; norm_num
  have hmc : (z - c) * (starRingEnd ℂ) (z - c) = (9 : ℂ) / 4 := by
    rw [Complex.mul_conj]; exact hns
  have hkey : (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c)
      = (z - c) * (starRingEnd ℂ) (z - ρ) := by
    have hconj : (starRingEnd ℂ) (z - ρ) = (starRingEnd ℂ) (z - c) - (starRingEnd ℂ) (ρ - c) := by
      rw [← map_sub]; congr 1; ring
    rw [hconj]
    conv_rhs => rw [mul_sub, hmc]
    ring
  rw [reflectedFactor, norm_div, hkey, norm_mul, Complex.norm_conj, hz]
  norm_num

theorem entire_zero_count_le {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ}
    (hFc : (1 : ℝ) / 4 ≤ ‖F c‖) {r R M : ℝ} (hr : 0 < r) (hrR : r < R) (hM : 1 ≤ M)
    (hbnd : ∀ z ∈ sphere c R, ‖F z‖ ≤ M) :
    ((∑ᶠ u, divisor F (closedBall c r) u : ℤ) : ℝ) ≤ Real.log (4 * M) / Real.log (R / r) := by
  have hRpos : 0 < R := hr.trans hrR
  have habsr : |r| = r := abs_of_pos hr
  have habsR : |R| = R := abs_of_pos hRpos
  have hcnorm : (0 : ℝ) < ‖F c‖ := by linarith
  have hcne : F c ≠ 0 := by intro h; rw [h, norm_zero] at hcnorm; exact lt_irrefl 0 hcnorm
  have hana : AnalyticOnNhd ℂ F (closedBall c |R|) :=
    (hF.differentiableOn.analyticOnNhd isOpen_univ).mono (Set.subset_univ _)
  have hjensen := hana.sum_divisor_le (by rw [habsr]; exact hr) (by rw [habsr, habsR]; exact hrR)
    hM hcne (by rw [habsR]; exact hbnd)
  rw [habsr] at hjensen
  refine le_trans hjensen ?_
  have hRr : 1 < R / r := (one_lt_div hr).mpr hrR
  have hlogpos : 0 < Real.log (R / r) := Real.log_pos hRr
  have hMpos : (0 : ℝ) < M := by linarith
  have hle1 : M / ‖F c‖ ≤ 4 * M := by rw [div_le_iff₀ hcnorm]; nlinarith only [hFc, hM]
  have hlog : Real.log (M / ‖F c‖) ≤ Real.log (4 * M) :=
    Real.log_le_log (div_pos hMpos hcnorm) hle1
  rw [div_le_div_iff_of_pos_right hlogpos]
  exact hlog

/-! ## 4. The generic ungated `L'/L − ∑ 1/(s−ρ)` numeric (mirror of `MaxModulus`, entire base) -/

/-- **Generic ungated Landau numeric.** For an entire `F` with center lower bound `‖F c‖ ≥ 1/4` and
sphere sup bounds `‖F‖ ≤ M₀` (`M₀ ≥ 1`) on the spheres `|z−c| = 7/4` and `|z−c| = 3/2`, there is a
finite zero set `Z` (multiplicities `m`) and an analytic non-vanishing remainder `h` with the
partial-fraction invariants, and — unconditionally — the numeric bound
`‖F'/F(s) − ∑_ρ m_ρ/(s−ρ)‖ ≤ 120·log(4 M₀)` for `‖s−c‖ ≤ 23/20`, `F s ≠ 0`.

This is `Salt.SW.LFunction_norm_logDeriv_sub_sum'` with the Dirichlet L-function replaced by an
arbitrary entire base `F`: `differentiable_LFunction` becomes `hF`, `LFunction_center_lower` becomes
`hFc`, the growth sphere/ball bounds become `hsphere74`/`hsphere32`, and the Jensen count becomes
`entire_zero_count_le`. The Blaschke maximum-modulus argument (re-factoring at radius `8/5`) is
carried over verbatim. -/
theorem entire_norm_logDeriv_sub_sum' {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c : ℂ} {M₀ : ℝ}
    (hM₀ : 1 ≤ M₀) (hFc : (1 : ℝ) / 4 ≤ ‖F c‖)
    (hsphere74 : ∀ z ∈ sphere c (7 / 4), ‖F z‖ ≤ M₀)
    (hsphere32 : ∀ z ∈ sphere c (3 / 2), ‖F z‖ ≤ M₀) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (h : ℂ → ℂ),
      (∑ ρ ∈ Z, (m ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6) ∧
      (∀ ρ ∈ Z, ρ ∈ ball c (3 / 2) ∧ F ρ = 0) ∧
      AnalyticOnNhd ℂ h (ball c (3 / 2)) ∧
      (∀ z ∈ ball c (3 / 2), h z ≠ 0) ∧
      Set.EqOn F (fun z => (∏ ρ ∈ Z, (z - ρ) ^ (m ρ)) * h z) (ball c (3 / 2)) ∧
      (∀ s ∈ ball c (3 / 2), F s ≠ 0 →
        logDeriv F s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ) = logDeriv h s) ∧
      (∀ s, ‖s - c‖ ≤ 23 / 20 → F s ≠ 0 →
        ‖logDeriv F s - ∑ ρ ∈ Z, (m ρ : ℂ) / (s - ρ)‖ ≤ 120 * Real.log (4 * M₀)) := by
  classical
  have hFc0 : F c ≠ 0 := by intro h0; rw [h0, norm_zero] at hFc; linarith
  -- Inlined factorization at radius `8/5` (exposing `m₈ = divisor.toNat`)
  set U : Set ℂ := ball c (8 / 5) with hU
  have hUo : IsOpen U := isOpen_ball
  have hpre : IsPreconnected U := (convex_ball c (8 / 5)).isPreconnected
  have hcU : c ∈ U := mem_ball_self (by norm_num)
  have hana_univ : AnalyticOnNhd ℂ F univ := hF.differentiableOn.analyticOnNhd isOpen_univ
  have hana : AnalyticOnNhd ℂ F U := hana_univ.mono (subset_univ _)
  have h₂f : ∀ u : U, meromorphicOrderAt F (u : ℂ) ≠ ⊤ := by
    intro u htop
    rw [meromorphicOrderAt_eq_top_iff] at htop
    have hfreq : ∃ᶠ z in 𝓝[≠] (u : ℂ), F z = 0 := htop.frequently
    have hz : Set.EqOn F 0 U :=
      hana.eqOn_zero_of_preconnected_of_frequently_eq_zero hpre u.2 hfreq
    exact hFc0 (hz hcU)
  have h₃f : (divisor F U).support.Finite :=
    divisor_ball_support_finite (hana_univ.mono (subset_univ _)).meromorphicOn
  obtain ⟨g₈, hg₈_ana, hg₈_ne, hg₈_eq⟩ := hana.meromorphicOn.extract_zeros_poles h₂f h₃f
  set Z₈ : Finset ℂ := h₃f.toFinset with hZ₈
  set m₈ : ℂ → ℕ := fun ρ => ((divisor F U) ρ).toNat with hm₈
  have hdivnn : ∀ u, 0 ≤ (divisor F U) u := hana.divisor_nonneg
  set P₈ : ℂ → ℂ := fun z => ∏ ρ ∈ Z₈, (z - ρ) ^ (m₈ ρ) with hP₈
  have hsub : mulSupport (fun u : ℂ => ((· - u) ^ (divisor F U u) : ℂ → ℂ)) ⊆ ↑Z₈ := by
    intro u hu
    simp only [hZ₈, Finite.coe_toFinset, Function.mem_support]
    intro hd0; apply hu; simp [hd0]
  have hfun : (∏ᶠ u, ((· - u) ^ (divisor F U u) : ℂ → ℂ)) = P₈ := by
    rw [finprod_eq_prod_of_mulSupport_subset _ hsub]
    funext z; rw [hP₈]
    simp only [Finset.prod_apply, Pi.pow_apply]
    apply Finset.prod_congr rfl; intro u _
    rw [← Int.toNat_of_nonneg (hdivnn u), zpow_natCast]
  have hg_eq2 : F =ᶠ[codiscreteWithin U] (fun z => P₈ z * g₈ z) := by
    filter_upwards [hg₈_eq] with z hz
    rw [hz, hfun]; simp [Pi.smul_apply', smul_eq_mul]
  have hP₈_ana : AnalyticOnNhd ℂ P₈ U := by
    rw [hP₈]
    exact Finset.analyticOnNhd_fun_prod Z₈ (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hP₈g_ana : AnalyticOnNhd ℂ (fun z => P₈ z * g₈ z) U := hP₈_ana.mul hg₈_ana
  have hev : ∀ᶠ z in 𝓝[≠] c, F z = P₈ z * g₈ z := by
    have h1 : ({z | F z = P₈ z * g₈ z} ∪ Uᶜ) ∈ 𝓝[≠] c :=
      mem_codiscreteWithin_iff_forall_mem_nhdsNE.mp hg_eq2 c hcU
    have h2 : U ∈ 𝓝[≠] c := mem_nhdsWithin_of_mem_nhds (hUo.mem_nhds hcU)
    filter_upwards [h1, h2] with z hz hzU
    rcases hz with hz | hz
    · exact hz
    · exact absurd hzU hz
  have hEqOn₈ : Set.EqOn F (fun z => P₈ z * g₈ z) U :=
    hana.eqOn_of_preconnected_of_frequently_eq hP₈g_ana hpre hcU hev.frequently
  have hg₈_ne' : ∀ z ∈ U, g₈ z ≠ 0 := fun z hz => hg₈_ne ⟨z, hz⟩
  have hmemZ₈ : ∀ ρ ∈ Z₈, ρ ∈ U ∧ F ρ = 0 := by
    intro ρ hρ
    have hρsupp : (divisor F U) ρ ≠ 0 := by
      rw [hZ₈, Finite.mem_toFinset, Function.mem_support] at hρ; exact hρ
    have hρU : ρ ∈ U := by
      by_contra hnU
      exact hρsupp (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hnU)
    refine ⟨hρU, ?_⟩
    by_contra hne0
    apply hρsupp
    rw [hana.divisor_apply hρU, (hana ρ hρU).analyticOrderAt_eq_zero.mpr hne0]; simp
  -- Regrouping the zeros `Z₈ = Z' ⊔ Zout` and the witness `h' = g₈·Pout`
  set Z' : Finset ℂ := Z₈.filter (fun ρ => ρ ∈ ball c (3 / 2)) with hZ'
  set Zout : Finset ℂ := Z₈.filter (fun ρ => ρ ∉ ball c (3 / 2)) with hZout
  set Pout : ℂ → ℂ := fun z => ∏ ρ ∈ Zout, (z - ρ) ^ (m₈ ρ) with hPout
  set h' : ℂ → ℂ := fun z => g₈ z * Pout z with hh'
  have hZ'mem : ∀ ρ ∈ Z', ρ ∈ ball c (3 / 2) := fun ρ hρ => (Finset.mem_filter.mp hρ).2
  have hZ'sub : ∀ ρ ∈ Z', ρ ∈ Z₈ := fun ρ hρ => (Finset.mem_filter.mp hρ).1
  have hZoutmem : ∀ ρ ∈ Zout, ρ ∉ ball c (3 / 2) := fun ρ hρ => (Finset.mem_filter.mp hρ).2
  have hball32_U : ball c (3 / 2) ⊆ U := by rw [hU]; exact ball_subset_ball (by norm_num)
  have hcb32_U : closedBall c (3 / 2) ⊆ U := by rw [hU]; exact closedBall_subset_ball (by norm_num)
  have inv_memb : ∀ ρ ∈ Z', ρ ∈ ball c (3 / 2) ∧ F ρ = 0 :=
    fun ρ hρ => ⟨hZ'mem ρ hρ, (hmemZ₈ ρ (hZ'sub ρ hρ)).2⟩
  have hPout_ana : AnalyticOnNhd ℂ Pout U := by
    rw [hPout]
    exact Finset.analyticOnNhd_fun_prod Zout (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hh'_ana_U : AnalyticOnNhd ℂ h' U := by rw [hh']; exact hg₈_ana.mul hPout_ana
  have inv_ana : AnalyticOnNhd ℂ h' (ball c (3 / 2)) := hh'_ana_U.mono hball32_U
  have hPout_ne : ∀ z ∈ ball c (3 / 2), Pout z ≠ 0 := by
    intro z hz
    rw [hPout]; apply Finset.prod_ne_zero_iff.mpr
    intro ρ hρ; apply pow_ne_zero; rw [sub_ne_zero]
    intro heq; exact (hZoutmem ρ hρ) (heq ▸ hz)
  have inv_ne : ∀ z ∈ ball c (3 / 2), h' z ≠ 0 := by
    intro z hz; rw [hh']; exact mul_ne_zero (hg₈_ne' z (hball32_U hz)) (hPout_ne z hz)
  have hP'_ana : AnalyticOnNhd ℂ (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) U :=
    Finset.analyticOnNhd_fun_prod Z' (fun ρ _ => by
      apply AnalyticOnNhd.pow; exact (analyticOnNhd_id.sub analyticOnNhd_const))
  have hsplit_prod : ∀ z : ℂ, P₈ z = (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * Pout z := by
    intro z
    rw [hP₈, hPout, hZ', hZout]
    exact (Finset.prod_filter_mul_prod_filter_not Z₈ (fun ρ => ρ ∈ ball c (3 / 2))
      (fun ρ => (z - ρ) ^ (m₈ ρ))).symm
  have inv_eqon : Set.EqOn F (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) (ball c (3 / 2)) := by
    intro z hz
    have hEz : F z = P₈ z * g₈ z := hEqOn₈ (hball32_U hz)
    rw [hEz, hsplit_prod z]
    change (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * Pout z * g₈ z
      = (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * (g₈ z * Pout z)
    ring
  have inv_ident : ∀ s ∈ ball c (3 / 2), F s ≠ 0 →
      logDeriv F s - ∑ ρ ∈ Z', (m₈ ρ : ℂ) / (s - ρ) = logDeriv h' s := by
    intro s hsU hsne
    have hsρ : ∀ ρ ∈ Z', s ≠ ρ := by
      intro ρ hρ hsρ; exact hsne (hsρ ▸ (hmemZ₈ ρ (hZ'sub ρ hρ)).2)
    have hP's : (∏ ρ ∈ Z', (s - ρ) ^ (m₈ ρ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun ρ hρ => pow_ne_zero _ (sub_ne_zero.mpr (hsρ ρ hρ))
    have hh's : h' s ≠ 0 := inv_ne s hsU
    have hlocal : F =ᶠ[𝓝 s] (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) := by
      filter_upwards [(isOpen_ball (x := c) (ε := 3 / 2)).mem_nhds hsU] with z hz
      exact inv_eqon hz
    have hlogL : logDeriv F s
        = logDeriv (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) s := by
      rw [logDeriv_apply, logDeriv_apply, hlocal.deriv_eq, hlocal.eq_of_nhds]
    have hlogmul : logDeriv (fun z => (∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) * h' z) s
        = logDeriv (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) s + logDeriv h' s :=
      logDeriv_mul s hP's hh's ((hP'_ana s (hball32_U hsU)).differentiableAt)
        ((hh'_ana_U s (hball32_U hsU)).differentiableAt)
    have hlogP' : logDeriv (fun z => ∏ ρ ∈ Z', (z - ρ) ^ (m₈ ρ)) s
        = ∑ ρ ∈ Z', (m₈ ρ : ℂ) / (s - ρ) := logDeriv_prod_pow Z' m₈ hsρ
    rw [hlogL, hlogmul, hlogP']; ring
  -- the zero count with the exact `log(7/6)` constant (divisor locality + Jensen)
  have hana32 : AnalyticOnNhd ℂ F (ball c (3 / 2)) := hana_univ.mono (subset_univ _)
  have hana_cb : AnalyticOnNhd ℂ F (closedBall c (3 / 2)) := hana_univ.mono (subset_univ _)
  have hloc : ∀ ρ ∈ Z', (divisor F U) ρ = (divisor F (ball c (3 / 2))) ρ := by
    intro ρ hρ
    rw [hana.meromorphicOn.divisor_apply (hball32_U (hZ'mem ρ hρ)),
        hana32.meromorphicOn.divisor_apply (hZ'mem ρ hρ)]
  have hsupp32 : (Function.support (fun u => divisor F (ball c (3 / 2)) u)) ⊆ ↑Z' := by
    intro ρ hρ
    rw [Function.mem_support] at hρ
    have hρ32 : ρ ∈ ball c (3 / 2) := by
      by_contra hn
      exact hρ (Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hn)
    have hloc' : (divisor F U) ρ = (divisor F (ball c (3 / 2))) ρ := by
      rw [hana.meromorphicOn.divisor_apply (hball32_U hρ32),
          hana32.meromorphicOn.divisor_apply hρ32]
    have hUne : (divisor F U) ρ ≠ 0 := by rw [hloc']; exact hρ
    have hρZ₈ : ρ ∈ Z₈ := by rw [hZ₈, Finite.mem_toFinset, Function.mem_support]; exact hUne
    rw [hZ', Finset.coe_filter]; exact ⟨hρZ₈, hρ32⟩
  have hcount : (∑ ρ ∈ Z', (m₈ ρ : ℝ)) ≤ Real.log (4 * M₀) / Real.log (7 / 6) := by
    have e1 : (∑ ρ ∈ Z', (m₈ ρ : ℤ)) = ∑ ρ ∈ Z', divisor F (ball c (3 / 2)) ρ := by
      apply Finset.sum_congr rfl; intro ρ hρ
      have hcast : ((m₈ ρ : ℤ)) = divisor F U ρ := Int.toNat_of_nonneg (hdivnn ρ)
      rw [hcast, hloc ρ hρ]
    have e2 : (∑ ρ ∈ Z', divisor F (ball c (3 / 2)) ρ)
        = ∑ᶠ u, divisor F (ball c (3 / 2)) u :=
      (finsum_eq_finsetSum_of_support_subset _ hsupp32).symm
    have hdle : ∀ u : ℂ, divisor F (ball c (3 / 2)) u ≤ divisor F (closedBall c (3 / 2)) u := by
      intro u
      by_cases hu : u ∈ ball c (3 / 2)
      · exact le_of_eq (by rw [hana32.divisor_apply hu,
          hana_cb.divisor_apply (ball_subset_closedBall hu)])
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
        exact hana_cb.divisor_nonneg u
    have hfin_ball : (Function.support (fun u => divisor F (ball c (3 / 2)) u)).Finite :=
      divisor_ball_support_finite hana_cb.meromorphicOn
    have hfin_cb : (Function.support (fun u => divisor F (closedBall c (3 / 2)) u)).Finite :=
      (divisor F (closedBall c (3 / 2))).finiteSupport (isCompact_closedBall _ _)
    have hmono : ∑ᶠ u, divisor F (ball c (3 / 2)) u
        ≤ ∑ᶠ u, divisor F (closedBall c (3 / 2)) u :=
      finsum_le_finsum hfin_ball hfin_cb hdle
    have hcountJ := entire_zero_count_le hF hFc (r := 3 / 2) (R := 7 / 4) (M := M₀)
      (by norm_num) (by norm_num) hM₀ hsphere74
    calc ∑ ρ ∈ Z', (m₈ ρ : ℝ)
        = ((∑ ρ ∈ Z', (m₈ ρ : ℤ) : ℤ) : ℝ) := by push_cast; ring
      _ = ((∑ᶠ u, divisor F (ball c (3 / 2)) u : ℤ) : ℝ) := by rw [e1, e2]
      _ ≤ ((∑ᶠ u, divisor F (closedBall c (3 / 2)) u : ℤ) : ℝ) := by exact_mod_cast hmono
      _ ≤ Real.log (4 * M₀) / Real.log (7 / 4 / (3 / 2)) := hcountJ
      _ = Real.log (4 * M₀) / Real.log (7 / 6) := by
          rw [show (7 : ℝ) / 4 / (3 / 2) = 7 / 6 by norm_num]
  -- `hsup` via the maximum-modulus principle
  have hsup : ∀ z ∈ ball c (3 / 2),
      ‖h' z * ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ)‖ ≤ M₀ := by
    set G : ℂ → ℂ := fun z => h' z * ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ) with hG
    have hrefl_ana : ∀ ρ, AnalyticOnNhd ℂ (reflectedFactor c ρ) U := by
      intro ρ
      have hden : AnalyticOnNhd ℂ (fun _ : ℂ => (3 : ℂ) / 2) U := analyticOnNhd_const
      have hnum : AnalyticOnNhd ℂ
          (fun z : ℂ => (9 : ℂ) / 4 - (starRingEnd ℂ) (ρ - c) * (z - c)) U :=
        analyticOnNhd_const.sub (analyticOnNhd_const.mul (analyticOnNhd_id.sub analyticOnNhd_const))
      exact hnum.div hden (fun z _ => by norm_num)
    have hrefprod_ana :
        AnalyticOnNhd ℂ (fun z => ∏ ρ ∈ Z', (reflectedFactor c ρ z) ^ (m₈ ρ)) U :=
      Finset.analyticOnNhd_fun_prod Z' (fun ρ _ => (hrefl_ana ρ).pow _)
    have hG_ana : AnalyticOnNhd ℂ G U := by rw [hG]; exact hh'_ana_U.mul hrefprod_ana
    have hdcc : DiffContOnCl ℂ G (ball c (3 / 2)) :=
      hG_ana.differentiableOn.diffContOnCl_ball hcb32_U
    have hbdry : ∀ w ∈ frontier (ball c (3 / 2)), ‖G w‖ ≤ M₀ := by
      intro w hw
      rw [frontier_ball c (by norm_num : (3 / 2 : ℝ) ≠ 0), mem_sphere, dist_eq_norm] at hw
      have hwU : w ∈ U := by rw [hU, mem_ball, dist_eq_norm, hw]; norm_num
      have hEw : F w = P₈ w * g₈ w := hEqOn₈ hwU
      have hnorm_refl : ‖∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)‖
          = ∏ ρ ∈ Z', ‖w - ρ‖ ^ (m₈ ρ) := by
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _
        rw [norm_pow, norm_reflectedFactor_eq_on_sphere c ρ hw]
      have hnorm_Pout : ‖Pout w‖ = ∏ ρ ∈ Zout, ‖w - ρ‖ ^ (m₈ ρ) := by
        change ‖∏ ρ ∈ Zout, (w - ρ) ^ (m₈ ρ)‖ = _
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _; rw [norm_pow]
      have hnorm_P₈ : ‖P₈ w‖ = ∏ ρ ∈ Z₈, ‖w - ρ‖ ^ (m₈ ρ) := by
        change ‖∏ ρ ∈ Z₈, (w - ρ) ^ (m₈ ρ)‖ = _
        rw [norm_prod]; apply Finset.prod_congr rfl; intro ρ _; rw [norm_pow]
      have hsplit_norm : (∏ ρ ∈ Z', ‖w - ρ‖ ^ (m₈ ρ)) * (∏ ρ ∈ Zout, ‖w - ρ‖ ^ (m₈ ρ))
          = ∏ ρ ∈ Z₈, ‖w - ρ‖ ^ (m₈ ρ) := by
        rw [hZ', hZout]
        exact Finset.prod_filter_mul_prod_filter_not Z₈ (fun ρ => ρ ∈ ball c (3 / 2)) _
      have hkey_norm : ‖Pout w * ∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)‖ = ‖P₈ w‖ := by
        rw [norm_mul, hnorm_Pout, hnorm_refl, hnorm_P₈, ← hsplit_norm]; ring
      have hGnorm : ‖G w‖ = ‖F w‖ := by
        have hGw : G w = g₈ w * (Pout w * ∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)) := by
          change h' w * (∏ ρ ∈ Z', (reflectedFactor c ρ w) ^ (m₈ ρ)) = _
          rw [show h' w = g₈ w * Pout w from rfl]; ring
        rw [hGw, norm_mul, hkey_norm, mul_comm, ← norm_mul, ← hEw]
      have hLw_bound : ‖F w‖ ≤ M₀ := hsphere32 w (by rw [mem_sphere, dist_eq_norm]; exact hw)
      calc ‖G w‖ = ‖F w‖ := hGnorm
        _ ≤ M₀ := hLw_bound
    intro z hz
    have hzcl : z ∈ closure (ball c (3 / 2)) := by
      rw [closure_ball c (by norm_num : (3 / 2 : ℝ) ≠ 0)]; exact ball_subset_closedBall hz
    exact norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdcc hbdry hzcl
  -- Assemble
  refine ⟨Z', m₈, h', hcount, inv_memb, inv_ana, inv_ne, inv_eqon, inv_ident, ?_⟩
  intro s hs hLs
  exact norm_logDeriv_sub_sum_of_blaschke hM₀ hFc (fun ρ hρ => (inv_memb ρ hρ).1) hcount

    inv_ana inv_ne inv_eqon inv_ident hsup hs hLs

end ShortPrimes.Disc

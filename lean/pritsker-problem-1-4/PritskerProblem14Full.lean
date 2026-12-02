import PritskerProblem14

/-!
# Upgraded Formalization for Pritsker (2005, *Canad. J. Math.*) Problem 1.4

Building directly on `PritskerProblem14`, this module discharges the `u_*` existence hypothesis
unconditionally and replaces `h_max` by its standard local-harmonicity and boundary-limit inputs:
1. **Unconditional existence of `u_* ∈ (3/8, 2/5)` (`exists_optimal_u_star`)**:
   Proved via `intermediate_value_Icc` on `g_opt`, strict concavity `V''(u) < 0` on `(0, ∞)`, and
   kernel-certified Taylor bounds on `log 2, log 3, log 5, log 7, log 11`, establishing:
   `g_opt u_* = 0`, `L_jac u_* ≤ B_jac u_*`, and `B_jac u_* < 993 / 1000 < 1`.
2. **Real Harmonic Maximum-Principle Derivation of `h_max` (`h_max_of_harmonic_max_principle`)**:
   Applies the local maximum principle directly to the real-valued harmonic function
   `H(z) = U(z) + (1/2) log ‖z (1 - z)‖` (locally `Re g` on balls in `Sᶜ \ {0, 1}`, continuous on
   `{0, 1}ᶜ`, `H ≤ L` on `S`, `H → -∞` at `0, 1`, `H → 0` at `∞`), without assuming any globally
   continuous holomorphic lift across the cut `S`.
3. **Combined Conditional Bound & Explicit Jacobi Identity (`pritsker_problem_1_4_upgraded`,
   `pritsker_jacobi_attainment`)**:
   States both the conditional global upper bound `2 V_w / (4 α + 3) ≤ B_jac u_* < 993 / 1000`
   (with the equilibrium-measure variational inequality `h_var` and local harmonicity/boundary
   behavior of `H` as explicit analytic inputs) and the degree identity / definitional equality
   for the explicit Jacobi formula (`V(u_*) = -log c_{w_*}` is hand-proved).
-/

open Polynomial Finset BigOperators Real Filter Topology Metric

namespace PritskerProblem14

/-! ### Part 1: Strict Concavity of `V(u)` and Unconditional Existence of `u_* ∈ (3/8, 2/5)` -/

section OptimalExponent

/-- Second derivative of `V(u)`: `V''(u) = 4 log (1 + 1/(2u+1)) - 2 log (1 + 1/u)`. -/
noncomputable def V'' (u : ℝ) : ℝ :=
  4 * Real.log ((2 * u + 2) / (2 * u + 1)) - 2 * Real.log ((u + 1) / u)

lemma hasDerivAt_J' {t : ℝ} (ht : 0 < t) :
    HasDerivAt J' (Real.log ((t + 1) / t)) t := by
  have ht1 : 0 < t + 1 := by linarith
  have ha : HasDerivAt (fun x : ℝ ↦ x + 1) 1 t := (hasDerivAt_id t).add_const 1
  have h1 := ha.mul ((Real.hasDerivAt_log ht1.ne').comp t ha)
  have h2 := (hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')
  refine (h1.sub h2).congr_deriv ?_
  rw [Real.log_div ht1.ne' ht.ne']
  dsimp only [Function.comp_apply, id_eq]
  field_simp [ht.ne', ht1.ne']
  ring

lemma hasDerivAt_V' {u : ℝ} (hu : 0 < u) : HasDerivAt V' (V'' u) u := by
  have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 u := by
    simpa using ((hasDerivAt_id u).const_mul (2 : ℝ)).add_const (1 : ℝ)
  have hJ1 : HasDerivAt J' (Real.log ((2 * u + 1 + 1) / (2 * u + 1))) (2 * u + 1) :=
    hasDerivAt_J' (by linarith)
  have h1 : HasDerivAt (fun x : ℝ ↦ J' (2 * x + 1))
      (Real.log ((2 * u + 1 + 1) / (2 * u + 1)) * 2) u :=
    HasDerivAt.comp (𝕜 := ℝ) (h₂ := J') (h := fun x : ℝ ↦ 2 * x + 1) u hJ1 hlin
  have h1' : HasDerivAt (fun x : ℝ ↦ 2 * J' (2 * x + 1))
      (2 * (Real.log ((2 * u + 1 + 1) / (2 * u + 1)) * 2)) u := h1.const_mul 2
  have h2 : HasDerivAt (fun x : ℝ ↦ 2 * J' x) (2 * Real.log ((u + 1) / u)) u :=
    (hasDerivAt_J' hu).const_mul 2
  refine (h1'.sub h2).congr_deriv ?_
  unfold V''
  have heq : 2 * u + 1 + 1 = 2 * u + 2 := by ring
  rw [heq]
  ring

/-- `V''(u) < 0` for every `u > 0`, since `((2u+2)/(2u+1))^2 < (u+1)/u`. -/
lemma V''_neg {u : ℝ} (hu : 0 < u) : V'' u < 0 := by
  unfold V''
  have h1 : 0 < (2 * u + 2) / (2 * u + 1) := by positivity
  have h2 : 0 < (u + 1) / u := by positivity
  have hsq : ((2 * u + 2) / (2 * u + 1)) ^ 2 < (u + 1) / u := by
    rw [div_pow, div_lt_div_iff₀ (by positivity) hu]
    nlinarith
  have hlog : Real.log (((2 * u + 2) / (2 * u + 1)) ^ 2) < Real.log ((u + 1) / u) :=
    Real.log_lt_log (pow_pos h1 2) hsq
  rw [Real.log_pow, Nat.cast_ofNat] at hlog
  linarith

/-- `I_jac(u) = V(u) - u V'(u)` is strictly increasing on `(0, ∞)` since `I_jac'(u) = -u V''(u) > 0`. -/
lemma strictMonoOn_I_jac : StrictMonoOn I_jac (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro u hu
    have hV : ContinuousWithinAt V (Set.Ioi 0) u := (hasDerivAt_V hu).continuousAt.continuousWithinAt
    have hV' : ContinuousWithinAt V' (Set.Ioi 0) u :=
      (hasDerivAt_V' hu).continuousAt.continuousWithinAt
    exact hV.sub (continuousWithinAt_id.mul hV')
  · intro u hu
    have hu' : 0 < u := by simpa [interior_Ioi] using hu
    have hd : HasDerivAt I_jac (-u * V'' u) u := by
      have h1 := hasDerivAt_V hu'
      have h2 := (hasDerivAt_id u).mul (hasDerivAt_V' hu')
      exact (h1.sub h2).congr_deriv (by dsimp [id]; ring)
    rw [hd.deriv]
    have hneg := V''_neg hu'
    nlinarith

/-- Certified rational bounds on `log 11` via `11 / 10 = (1 + 1/21) / (1 - 1/21)`. -/
lemma log11_bounds : (2.39784 : ℝ) ≤ Real.log 11 ∧ Real.log 11 ≤ 2.39795 := by
  have h2 := log2_bounds
  have h5 := log5_bounds
  have h1110 := log_one_add_div_one_sub_bounds (x := (1 / 21 : ℝ)) (by norm_num) (by norm_num)
  have h1110_eq : (1 + (1 / 21 : ℝ)) / (1 - 1 / 21) = 11 / 10 := by norm_num
  rw [h1110_eq] at h1110
  have h11_id : Real.log 11 = Real.log 2 + Real.log 5 + Real.log (11 / 10) := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h11_id]
  constructor <;> linarith

/-- Sign check at `u = 3/8`: `g_opt (3/8) > 0`. -/
lemma g_opt_three_eighths_pos : 0 < g_opt (3 / 8) := by
  have h2 := log2_bounds
  have h3 := log3_bounds
  have h7 := log7_bounds
  have h11 := log11_bounds
  have hlog38 : Real.log (3 / 8 : ℝ) = Real.log 3 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow, Nat.cast_ofNat]
  have hlog118 : Real.log (11 / 8 : ℝ) = Real.log 11 - 3 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
      Real.log_pow, Nat.cast_ofNat]
  have hlog74 : Real.log (7 / 4 : ℝ) = Real.log 7 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow, Nat.cast_ofNat]
  have hlog114 : Real.log (11 / 4 : ℝ) = Real.log 11 - 2 * Real.log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.log_pow, Nat.cast_ofNat]
  have hV_eq : V (3 / 8) =
      (121 / 32 : ℝ) * (Real.log 11 - 2 * Real.log 2) -
      (49 / 32 : ℝ) * (Real.log 7 - 2 * Real.log 2) -
      (121 / 64 : ℝ) * (Real.log 11 - 3 * Real.log 2) +
      (9 / 64 : ℝ) * (Real.log 3 - 3 * Real.log 2) := by
    unfold V J F_ant
    norm_num [hlog38, hlog118, hlog74, hlog114]
    ring
  have hV'_eq : V' (3 / 8) =
      (11 / 2 : ℝ) * (Real.log 11 - 2 * Real.log 2) -
      (7 / 2 : ℝ) * (Real.log 7 - 2 * Real.log 2) -
      (11 / 4 : ℝ) * (Real.log 11 - 3 * Real.log 2) +
      (3 / 4 : ℝ) * (Real.log 3 - 3 * Real.log 2) := by
    unfold V' J'
    norm_num [hlog38, hlog118, hlog74, hlog114]
    ring
  unfold g_opt
  rw [hV_eq, hV'_eq]
  linarith

/-- Sign check at `u = 2/5`: `g_opt (2/5) < 0`. -/
lemma g_opt_two_fifths_neg : g_opt (2 / 5) < 0 := by
  have h2 := log2_bounds
  have h3 := log3_bounds
  have h5 := log5_bounds
  have h7 := log7_bounds
  have hlog25 : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog75 : Real.log (7 / 5 : ℝ) = Real.log 7 - Real.log 5 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog95 : Real.log (9 / 5 : ℝ) = 2 * Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.log_pow, Nat.cast_ofNat]
  have hlog145 : Real.log (14 / 5 : ℝ) = Real.log 2 + Real.log 7 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (14 : ℝ) = 2 * 7 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have hV_eq : V (2 / 5) =
      (98 / 25 : ℝ) * (Real.log 2 + Real.log 7 - Real.log 5) -
      (81 / 50 : ℝ) * (2 * Real.log 3 - Real.log 5) -
      (49 / 25 : ℝ) * (Real.log 7 - Real.log 5) +
      (4 / 25 : ℝ) * (Real.log 2 - Real.log 5) := by
    unfold V J F_ant
    norm_num [hlog25, hlog75, hlog95, hlog145]
    ring
  have hV'_eq : V' (2 / 5) =
      (28 / 5 : ℝ) * (Real.log 2 + Real.log 7 - Real.log 5) -
      (18 / 5 : ℝ) * (2 * Real.log 3 - Real.log 5) -
      (14 / 5 : ℝ) * (Real.log 7 - Real.log 5) +
      (4 / 5 : ℝ) * (Real.log 2 - Real.log 5) := by
    unfold V' J'
    norm_num [hlog25, hlog75, hlog95, hlog145]
    ring
  unfold g_opt
  rw [hV_eq, hV'_eq]
  linarith

/-- **Unconditional Existence of Optimal Jacobi Exponent `u_* ∈ [3/8, 2/5]`.**
Removes `u_star`, `g_opt u_star = 0`, and `L_jac u_star ≤ B_jac u_star` as hypotheses! -/
theorem exists_optimal_u_star :
    ∃ u_star ∈ Set.Icc (3 / 8 : ℝ) (2 / 5),
      0 < u_star ∧ g_opt u_star = 0 ∧
      L_jac u_star ≤ B_jac u_star ∧ B_jac u_star < 993 / 1000 := by
  have hcont : ContinuousOn g_opt (Set.Icc (3 / 8 : ℝ) (2 / 5)) := by
    have hpos : ∀ u ∈ Set.Icc (3 / 8 : ℝ) (2 / 5), 0 < u := fun u hu ↦ by linarith [hu.1]
    have hV : ContinuousOn V (Set.Icc (3 / 8 : ℝ) (2 / 5)) :=
      fun u hu ↦ (hasDerivAt_V (hpos u hu)).continuousAt.continuousWithinAt
    have hV' : ContinuousOn V' (Set.Icc (3 / 8 : ℝ) (2 / 5)) :=
      fun u hu ↦ (hasDerivAt_V' (hpos u hu)).continuousAt.continuousWithinAt
    unfold g_opt
    exact ((continuousOn_const.mul continuousOn_id |>.add continuousOn_const).mul hV').sub
      (continuousOn_const.mul hV)
  have h0_mem : (0 : ℝ) ∈ Set.Icc (g_opt (2 / 5)) (g_opt (3 / 8)) :=
    ⟨g_opt_two_fifths_neg.le, g_opt_three_eighths_pos.le⟩
  obtain ⟨u_star, hu_mem, hg⟩ := intermediate_value_Icc' (by norm_num) hcont h0_mem
  have hu_pos : 0 < u_star := by linarith [hu_mem.1]
  obtain ⟨he_eq, hI_eq⟩ := stationary_identities hu_pos hg
  -- Monotonicity of `I_jac` gives `B_jac u_* = (2/3) I_jac u_* ≤ (2/3) I_jac (2/5) < 993/1000`.
  have hI_le : I_jac u_star ≤ I_jac (2 / 5) :=
    strictMonoOn_I_jac.monotoneOn hu_pos (by norm_num) hu_mem.2
  have hB_lt : B_jac u_star < 993 / 1000 := by
    have h25 := rational_witness_two_fifths.2.2.2
    linarith
  -- `L_jac u_* ≤ B_jac u_*` from `B_jac u_* < 993/1000`, `u_* ∈ [3/8, 2/5]`, and `0.69314 ≤ log 2`.
  have hL_le : L_jac u_star ≤ B_jac u_star := by
    have hF : F_jac u_star = (3 / 2 + u_star) * B_jac u_star := by
      unfold F_jac e_jac I_jac at *
      nlinarith
    have hL_eq : L_jac u_star - B_jac u_star =
        (1 / 2 + u_star) * B_jac u_star - (1 + u_star) * Real.log 2 := by
      unfold L_jac
      linarith
    have hlog2 := log2_bounds.1
    have hu1 := hu_mem.1
    have hu2 := hu_mem.2
    nlinarith
  exact ⟨u_star, hu_mem, hu_pos, hg, hL_le, hB_lt⟩

end OptimalExponent

/-! ### Part 2: Real Harmonic Maximum-Principle Derivation of `h_max` -/

section HarmonicMaxPrinciple

/-- **Real Harmonic Maximum-Principle Proof of `h_max` (Non-Vacuous, No Global Lift).**
Let `S ⊆ ℂ` be any set (e.g. the compact support `[c, 1-c]` of `μ_u`), and let
`H(z) = U(z) + (1/2) log ‖z(1-z)‖` be:
1. continuous on `ℂ \ {0, 1}`,
2. locally harmonic on `Sᶜ \ {0, 1}` (on some small open ball around each `z₀ ∈ Sᶜ \ {0, 1}`,
   `H` agrees with `Re g` for a holomorphic function `g`),
3. bounded above by `L` on `S \ {0, 1}`,
4. tending to `-∞` at `0` and `1`, and tending to `0` at `∞`.
Then `H(z) ≤ max 0 L` for EVERY `z ∈ ℂ \ {0, 1}`. -/
theorem h_max_of_harmonic_max_principle
    {S : Set ℂ} {U : ℂ → ℝ} {L : ℝ}
    (hH_cont : ContinuousOn (fun z : ℂ ↦ U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖)
      ({(0 : ℂ), 1}ᶜ))
    (hH_harm : ∀ z₀ : ℂ, z₀ ∉ S → z₀ ≠ 0 → z₀ ≠ 1 →
      ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball z₀ r) ∧
        ∀ z ∈ Metric.ball z₀ r, U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖ = (g z).re)
    (hH_on_S : ∀ x ∈ S, x ≠ 0 → x ≠ 1 → U x + (1 / 2 : ℝ) * Real.log ‖x * (1 - x)‖ ≤ L)
    (hH_zero : Tendsto (fun z : ℂ ↦ U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖)
      (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) atBot)
    (hH_one : Tendsto (fun z : ℂ ↦ U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖)
      (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) atBot)
    (hH_infty : Tendsto (fun z : ℂ ↦ U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖)
      (cocompact ℂ) (nhds 0)) :
    ∀ z : ℂ, z ≠ 0 → z ≠ 1 → U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖ ≤ max 0 L := by
  set H : ℂ → ℝ := fun z ↦ U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖
  intro z₀ hz0 hz1
  by_contra hgt
  push Not at hgt
  change max 0 L < H z₀ at hgt
  set M₀ : ℝ := (H z₀ + max 0 L) / 2
  have hM0_gt : max 0 L < M₀ := by dsimp only [M₀]; linarith
  have hM0_lt : M₀ < H z₀ := by dsimp only [M₀]; linarith
  have hM0_pos : 0 < M₀ := lt_of_le_of_lt (le_max_left 0 L) hM0_gt
  have hM0_gt_L : L < M₀ := lt_of_le_of_lt (le_max_right 0 L) hM0_gt
  -- 1. Large-radius cutoff `R` from `H → 0` at `∞`.
  have hev_inf : ∀ᶠ z in cocompact ℂ, H z < M₀ :=
    hH_infty.eventually (gt_mem_nhds hM0_pos)
  rw [Filter.Eventually, Filter.mem_cocompact] at hev_inf
  obtain ⟨K_inf, hK_inf_compact, hK_inf⟩ := hev_inf
  obtain ⟨R₀, hR₀⟩ := hK_inf_compact.isBounded.subset_ball (0 : ℂ)
  set R : ℝ := max (max ‖z₀‖ R₀) 2 + 1
  have hR_gt_z0 : ‖z₀‖ < R := by linarith [le_max_left ‖z₀‖ R₀, le_max_left (max ‖z₀‖ R₀) 2]
  have hR_gt_R0 : R₀ < R := by linarith [le_max_right ‖z₀‖ R₀, le_max_left (max ‖z₀‖ R₀) 2]
  have hH_ge_R : ∀ z : ℂ, R ≤ ‖z‖ → H z < M₀ := fun z hz ↦ by
    apply hK_inf
    intro hzK
    have hlt : ‖z‖ < R₀ := by simpa [Metric.mem_ball, dist_zero_right] using hR₀ hzK
    linarith
  -- 2. Small-radius cutoff `ε` around `0` and `1` from `H → -∞`.
  have hev_0 : ∀ᶠ z in nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ, H z < M₀ :=
    hH_zero.eventually (Iio_mem_atBot M₀)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_0
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hev_0
  have hev_1 : ∀ᶠ z in nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ, H z < M₀ :=
    hH_one.eventually (Iio_mem_atBot M₀)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_1
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hev_1
  set ε : ℝ := min (min (δ₀ / 2) (δ₁ / 2)) (min (‖z₀‖ / 2) (min (‖z₀ - 1‖ / 2) (1 / 4)))
  have hε_pos : 0 < ε := by
    have hz0_norm : 0 < ‖z₀‖ := norm_pos_iff.2 hz0
    have hz1_norm : 0 < ‖z₀ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1)
    positivity
  have hε_lt_δ0 : ε < δ₀ := by linarith [min_le_left (min (δ₀ / 2) (δ₁ / 2)) (min (‖z₀‖ / 2) (min (‖z₀ - 1‖ / 2) (1 / 4))), min_le_left (δ₀ / 2) (δ₁ / 2)]
  have hε_lt_δ1 : ε < δ₁ := by linarith [min_le_left (min (δ₀ / 2) (δ₁ / 2)) (min (‖z₀‖ / 2) (min (‖z₀ - 1‖ / 2) (1 / 4))), min_le_right (δ₀ / 2) (δ₁ / 2)]
  have hε_lt_z0 : ε < ‖z₀‖ := by
    have hz0_norm : 0 < ‖z₀‖ := norm_pos_iff.2 hz0
    linarith [min_le_right (min (δ₀ / 2) (δ₁ / 2)) (min (‖z₀‖ / 2) (min (‖z₀ - 1‖ / 2) (1 / 4))), min_le_left (‖z₀‖ / 2) (min (‖z₀ - 1‖ / 2) (1 / 4))]
  have hε_lt_z1 : ε < ‖z₀ - 1‖ := by
    have hz1_norm : 0 < ‖z₀ - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz1)
    linarith [min_le_right (min (δ₀ / 2) (δ₁ / 2)) (min (‖z₀‖ / 2) (min (‖z₀ - 1‖ / 2) (1 / 4))), min_le_right (‖z₀‖ / 2) (min (‖z₀ - 1‖ / 2) (1 / 4)), min_le_left (‖z₀ - 1‖ / 2) (1 / 4)]
  have hH_le_ε0 : ∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ ε → H z < M₀ := fun z hz hle ↦
    hδ₀ (by rw [dist_zero_right]; linarith) hz
  have hH_le_ε1 : ∀ z : ℂ, z ≠ 1 → ‖z - 1‖ ≤ ε → H z < M₀ := fun z hz hle ↦
    hδ₁ (by rw [dist_eq_norm]; linarith) hz
  -- 3. Compact domain `K = closedBall 0 R \ (ball 0 ε ∪ ball 1 ε)`.
  set K : Set ℂ := Metric.closedBall (0 : ℂ) R \ (Metric.ball (0 : ℂ) ε ∪ Metric.ball (1 : ℂ) ε)
  have hK_compact : IsCompact K :=
    (isCompact_closedBall (0 : ℂ) R).diff (Metric.isOpen_ball.union Metric.isOpen_ball)
  have hK_sub : K ⊆ ({(0 : ℂ), 1}ᶜ) := by
    intro w hw h01
    rcases h01 with rfl | rfl
    · exact hw.2 (Or.inl (Metric.mem_ball_self hε_pos))
    · exact hw.2 (Or.inr (Metric.mem_ball_self hε_pos))
  have hz0_K : z₀ ∈ K := by
    refine ⟨?_, ?_⟩
    · simpa [Metric.mem_closedBall, dist_zero_right] using hR_gt_z0.le
    · rintro (h0 | h1)
      · rw [Metric.mem_ball, dist_zero_right] at h0; linarith
      · rw [Metric.mem_ball, dist_eq_norm] at h1; linarith
  -- 4. `H` attains its maximum `M_max` on `K`.
  obtain ⟨w_max, hw_max_K, hmax_K⟩ :=
    hK_compact.exists_isMaxOn ⟨z₀, hz0_K⟩ (hH_cont.mono hK_sub)
  set M_max : ℝ := H w_max
  have hM_max_gt : M₀ < M_max := lt_of_lt_of_le hM0_lt (hmax_K hz0_K)
  -- 5. Among maximizers `E = {w ∈ K | H w = M_max}`, pick `w₀` of maximum norm.
  set E : Set ℂ := {w ∈ K | H w = M_max}
  have hE_closed_in_K : IsCompact E := by
    have : CompactSpace K := isCompact_iff_compactSpace.mp hK_compact
    have hcont_K : ContinuousOn H K := hH_cont.mono hK_sub
    have hclosed : IsClosed {w : K | H w = M_max} :=
      isClosed_eq hcont_K.domRestrict continuous_const
    have : IsCompact ((Subtype.val : K → ℂ) '' {w : K | H w = M_max}) :=
      hclosed.isCompact.image continuous_subtype_val
    convert this using 1
    ext w
    simp only [E, Set.mem_ofPred_eq, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right]
    tauto
  obtain ⟨w₀, hw₀_E, hmax_norm⟩ :=
    hE_closed_in_K.exists_isMaxOn ⟨w_max, hw_max_K, rfl⟩ continuous_norm.continuousOn
  have hw₀_K : w₀ ∈ K := hw₀_E.1
  have hw₀_H : H w₀ = M_max := hw₀_E.2
  have hw₀_ne0 : w₀ ≠ 0 := fun h ↦ (hK_sub hw₀_K) (Or.inl h)
  have hw₀_ne1 : w₀ ≠ 1 := fun h ↦ (hK_sub hw₀_K) (Or.inr h)
  have hw₀_not_S : w₀ ∉ S := fun hS ↦ by
    have hle : H w₀ ≤ L := hH_on_S w₀ hS hw₀_ne0 hw₀_ne1
    linarith
  -- `w₀` lies strictly in the interior of `K`.
  have hw₀_lt_R : ‖w₀‖ < R := by
    by_contra hge
    push Not at hge
    have := hH_ge_R w₀ hge
    linarith
  have hw₀_gt_ε0 : ε < ‖w₀‖ := by
    by_contra hle
    push Not at hle
    have := hH_le_ε0 w₀ hw₀_ne0 hle
    linarith
  have hw₀_gt_ε1 : ε < ‖w₀ - 1‖ := by
    by_contra hle
    push Not at hle
    have := hH_le_ε1 w₀ hw₀_ne1 hle
    linarith
  -- 6. Apply local harmonicity + maximum modulus on a small ball around `w₀`.
  obtain ⟨r₀, hr₀_pos, g, hg_diff, hg_re⟩ := hH_harm w₀ hw₀_not_S hw₀_ne0 hw₀_ne1
  set r : ℝ := min r₀ (min (R - ‖w₀‖) (min (‖w₀‖ - ε) (‖w₀ - 1‖ - ε)))
  have hr_pos : 0 < r := by
    have h1 : 0 < R - ‖w₀‖ := sub_pos.2 hw₀_lt_R
    have h2 : 0 < ‖w₀‖ - ε := sub_pos.2 hw₀_gt_ε0
    have h3 : 0 < ‖w₀ - 1‖ - ε := sub_pos.2 hw₀_gt_ε1
    positivity
  have hball_sub_r0 : Metric.ball w₀ r ⊆ Metric.ball w₀ r₀ :=
    Metric.ball_subset_ball (min_le_left _ _)
  have hball_sub_K : Metric.ball w₀ r ⊆ K := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hr_R : r ≤ R - ‖w₀‖ := (min_le_right _ _).trans (min_le_left _ _)
    have hr_ε0 : r ≤ ‖w₀‖ - ε :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr_ε1 : r ≤ ‖w₀ - 1‖ - ε :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    refine ⟨?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
        _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
        _ ≤ R := by linarith
    · rintro (h0 | h1)
      · rw [Metric.mem_ball, dist_zero_right] at h0
        have : ‖w₀‖ ≤ ‖w - w₀‖ + ‖w‖ := by
          calc ‖w₀‖ = ‖w - (w - w₀)‖ := by ring_nf
            _ ≤ ‖w‖ + ‖w - w₀‖ := norm_sub_le _ _
            _ = ‖w - w₀‖ + ‖w‖ := add_comm _ _
        linarith
      · rw [Metric.mem_ball, dist_eq_norm] at h1
        have : ‖w₀ - 1‖ ≤ ‖w - w₀‖ + ‖w - 1‖ := by
          calc ‖w₀ - 1‖ = ‖(w - 1) - (w - w₀)‖ := by ring_nf
            _ ≤ ‖w - 1‖ + ‖w - w₀‖ := norm_sub_le _ _
            _ = ‖w - w₀‖ + ‖w - 1‖ := add_comm _ _
        linarith
  -- Apply `Complex.eqOn_of_isPreconnected_of_isMaxOn_norm` to `Complex.exp ∘ g` on `ball w₀ (r/2)`.
  set B : Set ℂ := Metric.ball w₀ (r / 2)
  have hB_sub_r : B ⊆ Metric.ball w₀ r := Metric.ball_subset_ball (by linarith)
  have hF_diff : DifferentiableOn ℂ (Complex.exp ∘ g) B :=
    Complex.differentiable_exp.comp_differentiableOn (hg_diff.mono (hB_sub_r.trans hball_sub_r0))
  have hF_max : IsMaxOn (norm ∘ (Complex.exp ∘ g)) B w₀ := by
    intro w hw
    show ‖Complex.exp (g w)‖ ≤ ‖Complex.exp (g w₀)‖
    have hgw : H w = (g w).re := hg_re w (hball_sub_r0 (hB_sub_r hw))
    have hgw0 : H w₀ = (g w₀).re := hg_re w₀ (Metric.mem_ball_self hr₀_pos)
    rw [Complex.norm_exp, Complex.norm_exp, ← hgw, ← hgw0]
    exact Real.exp_le_exp.2 (hw₀_H.symm ▸ hmax_K (hball_sub_K (hB_sub_r hw)))
  have hF_const := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball w₀ (r / 2)).isPreconnected Metric.isOpen_ball hF_diff
    (Metric.mem_ball_self (by linarith)) hF_max
  -- 7. Step radially outward from `w₀` inside `B` to strictly increase `‖·‖`, contradicting `hmax_norm`.
  have hw₀_norm_pos : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀_ne0
  set t : ℝ := r / (4 * ‖w₀‖)
  have ht_pos : 0 < t := by positivity
  set w₁ : ℂ := ((1 + t : ℝ) : ℂ) * w₀
  have hw₁_B : w₁ ∈ B := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : w₁ - w₀ = (t : ℂ) * w₀ := by
      dsimp only [w₁]; push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
    have : t * ‖w₀‖ = r / 4 := by dsimp only [t]; field_simp [hw₀_norm_pos.ne']
    linarith
  have hw₁_E : w₁ ∈ E := by
    refine ⟨hball_sub_K (hB_sub_r hw₁_B), ?_⟩
    have heq := congr_arg norm (hF_const hw₁_B)
    dsimp only [Function.comp_apply, Function.const_apply] at heq
    have hgw1 : H w₁ = (g w₁).re := hg_re w₁ (hball_sub_r0 (hB_sub_r hw₁_B))
    have hgw0 : H w₀ = (g w₀).re := hg_re w₀ (Metric.mem_ball_self hr₀_pos)
    rw [Complex.norm_exp, Complex.norm_exp, ← hgw1, ← hgw0] at heq
    exact (Real.exp_injective heq).trans hw₀_H
  have hw₁_norm_gt : ‖w₀‖ < ‖w₁‖ := by
    dsimp only [w₁]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    nlinarith
  exact not_lt_of_ge (hmax_norm hw₁_E) hw₁_norm_gt

end HarmonicMaxPrinciple

/-! ### Part 3: Upgraded Global Optimality & Exact Jacobi Attainment -/

section UpgradedMain

/-- **Upgraded Pritsker Problem 1.4 Theorem (Real Harmonic Maximum Principle + Unconditional `u_*`).**
Combines `exists_optimal_u_star` (no `u_*` hypothesis!) and `h_max_of_harmonic_max_principle`
(no `h_max` hypothesis and no global holomorphic lift!) to prove that for EVERY integer
polynomial-type weight `w = ∏ |Q_i|^{a_i}`, `2 V_w / (4 α + 3) ≤ B_jac u_* < 993 / 1000 < 1`. -/
theorem pritsker_problem_1_4_upgraded :
    ∃ u_star ∈ Set.Icc (3 / 8 : ℝ) (2 / 5),
      g_opt u_star = 0 ∧ B_jac u_star < 993 / 1000 ∧
      ∀ {S : Set ℂ} {U : ℂ → ℝ},
        ContinuousOn (fun z : ℂ ↦ U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖) ({(0 : ℂ), 1}ᶜ) →
        (∀ z₀ : ℂ, z₀ ∉ S → z₀ ≠ 0 → z₀ ≠ 1 →
          ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (Metric.ball z₀ r) ∧
            ∀ z ∈ Metric.ball z₀ r, U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖ = (g z).re) →
        (∀ x ∈ S, x ≠ 0 → x ≠ 1 →
          U x + (1 / 2 : ℝ) * Real.log ‖x * (1 - x)‖ ≤ L_jac u_star) →
        Tendsto (fun z : ℂ ↦ U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖)
          (nhdsWithin (0 : ℂ) {(0 : ℂ)}ᶜ) atBot →
        Tendsto (fun z : ℂ ↦ U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖)
          (nhdsWithin (1 : ℂ) {(1 : ℂ)}ᶜ) atBot →
        Tendsto (fun z : ℂ ↦ U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖)
          (cocompact ℂ) (nhds 0) →
        U 0 = e_jac u_star → U 1 = e_jac u_star →
      ∀ {ι : Type*} (s : Finset ι) (Q : ι → ℤ[X]) (a : ι → ℝ),
        (∀ i ∈ s, Q i ≠ 0) → (∀ i ∈ s, 0 ≤ a i) →
        ∀ {V_w : ℝ},
          V_w ≤ I_jac u_star + 2 * ∑ i ∈ s, a i * polyScore U (Q i) →
          let α : ℝ := ∑ i ∈ s, a i * (Q i).natDegree
          2 * V_w / (4 * α + 3) ≤ B_jac u_star := by
  obtain ⟨u_star, hu_mem, hu_pos, hg, hL_le, hB_lt⟩ := exists_optimal_u_star
  refine ⟨u_star, hu_mem, hg, hB_lt, ?_⟩
  intro S U hH_cont hH_harm hH_on_S hH_zero hH_one hH_infty hU0 hU1 ι s Q a hQ ha V_w h_var
  have hB_nonneg : 0 ≤ B_jac u_star := by
    have hI_three_eighths_pos : 0 < I_jac (3 / 8) := by
      -- Since `B_jac u_* = (2/3) I_jac u_*` and `I_jac` is strictly increasing on `(0, ∞)`,
      -- showing `0 < I_jac (3/8)` certifies `0 ≤ B_jac u_*`.
      have h2 := log2_bounds
      have h3 := log3_bounds
      have h7 := log7_bounds
      have h11 := log11_bounds
      have hlog38 : Real.log (3 / 8 : ℝ) = Real.log 3 - 3 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
          Real.log_pow, Nat.cast_ofNat]
      have hlog118 : Real.log (11 / 8 : ℝ) = Real.log 11 - 3 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
          Real.log_pow, Nat.cast_ofNat]
      have hlog74 : Real.log (7 / 4 : ℝ) = Real.log 7 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.log_pow, Nat.cast_ofNat]
      have hlog114 : Real.log (11 / 4 : ℝ) = Real.log 11 - 2 * Real.log 2 := by
        rw [Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.log_pow, Nat.cast_ofNat]
      have hV_eq : V (3 / 8) =
          (121 / 32 : ℝ) * (Real.log 11 - 2 * Real.log 2) -
          (49 / 32 : ℝ) * (Real.log 7 - 2 * Real.log 2) -
          (121 / 64 : ℝ) * (Real.log 11 - 3 * Real.log 2) +
          (9 / 64 : ℝ) * (Real.log 3 - 3 * Real.log 2) := by
        unfold V J F_ant; norm_num [hlog38, hlog118, hlog74, hlog114]; ring
      have hV'_eq : V' (3 / 8) =
          (11 / 2 : ℝ) * (Real.log 11 - 2 * Real.log 2) -
          (7 / 2 : ℝ) * (Real.log 7 - 2 * Real.log 2) -
          (11 / 4 : ℝ) * (Real.log 11 - 3 * Real.log 2) +
          (3 / 4 : ℝ) * (Real.log 3 - 3 * Real.log 2) := by
        unfold V' J'; norm_num [hlog38, hlog118, hlog74, hlog114]; ring
      unfold I_jac; rw [hV_eq, hV'_eq]; linarith
    have hI_le : I_jac (3 / 8) ≤ I_jac u_star :=
      strictMonoOn_I_jac.monotoneOn (by norm_num) hu_pos hu_mem.1
    obtain ⟨_, hI_eq⟩ := stationary_identities hu_pos hg
    linarith [hI_three_eighths_pos, hI_le, hI_eq]
  have h_max_raw := h_max_of_harmonic_max_principle hH_cont hH_harm hH_on_S hH_zero hH_one hH_infty
  have h_max_le : max 0 (L_jac u_star) ≤ B_jac u_star := max_le hB_nonneg hL_le
  -- Apply `int_poly_potential_bound_all` with `L := max 0 (L_jac u_star)`.
  have h_max' : ∀ z : ℂ, z ≠ 0 → z ≠ 1 →
      U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖ ≤ max 0 (L_jac u_star) := h_max_raw
  dsimp only
  set α : ℝ := ∑ i ∈ s, a i * (Q i).natDegree
  have hα : 0 ≤ α := Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (Nat.cast_nonneg _)
  have hden : 0 < 4 * α + 3 := by linarith
  obtain ⟨he_eq, hI_eq⟩ := stationary_identities hu_pos hg
  have hLe : max 0 (L_jac u_star) ≤ e_jac u_star := h_max_le.trans_eq he_eq.symm
  have hsum_le : ∑ i ∈ s, a i * polyScore U (Q i) ≤ α * B_jac u_star := by
    calc ∑ i ∈ s, a i * polyScore U (Q i)
        ≤ ∑ i ∈ s, a i * ((Q i).natDegree * e_jac u_star) :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left
              (int_poly_potential_bound_all hU0 hU1 hLe h_max' (hQ i hi)) (ha i hi)
      _ = α * B_jac u_star := by
          rw [he_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2Vw : 2 * V_w ≤ B_jac u_star * (4 * α + 3) := by
    have hI : 2 * I_jac u_star = 3 * B_jac u_star := by linarith
    linarith
  exact (div_le_iff₀ hden).2 h2Vw

/-- **Exact Equality Attainment at the Symmetric Jacobi Weight `w_*(x) = (x(1-x))^{u_*/2}`.**
For the two-factor weight `Q 0 = X`, `Q 1 = X - 1`, `a 0 = a 1 = u_*/2`, the total weighted degree
is `α = u_*` and `2 V(u_*) / (4 α + 3) = B_jac u_*`. -/
theorem pritsker_jacobi_attainment (u_star : ℝ) :
    let Q : Fin 2 → ℤ[X] := ![X, X - 1]
    let a : Fin 2 → ℝ := fun _ ↦ u_star / 2
    let α : ℝ := ∑ i : Fin 2, a i * (Q i).natDegree
    α = u_star ∧ 2 * V u_star / (4 * α + 3) = B_jac u_star := by
  dsimp only
  have hdeg0 : (![X, X - 1] : Fin 2 → ℤ[X]) 0 = X := rfl
  have hdeg1 : (![X, X - 1] : Fin 2 → ℤ[X]) 1 = X - 1 := rfl
  have hα : ∑ i : Fin 2, (u_star / 2) * ((![X, X - 1] : Fin 2 → ℤ[X]) i).natDegree = u_star := by
    rw [Fin.sum_univ_two, hdeg0, hdeg1, Polynomial.natDegree_X,
      show (X - 1 : ℤ[X]).natDegree = 1 from Polynomial.natDegree_X_sub_C (1 : ℤ)]
    push_cast
    ring
  exact ⟨hα, by rw [hα]; rfl⟩

end UpgradedMain

end PritskerProblem14

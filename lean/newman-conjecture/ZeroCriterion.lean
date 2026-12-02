import TimeZero

noncomputable section
open Filter Set
open scoped Topology
namespace Newman

/-- Each index represents one zero with its multiplicity. -/
theorem unbounded_zeros_of_test_sums {ι : Type*} (ε : ℝ) (zeroAt : ι → ℂ)
    (hzero : ∀ i, H (-ε) (zeroAt i) = 0)
    (localFinite : ∀ R : ℝ, {i | ‖zeroAt i‖ ≤ R}.Finite)
    (test : ℕ → ι → ℝ) (Q : ℕ → ℝ)
    (sumQ : ∀ j, HasSum (test j) (Q j))
    (positiveReal : ∀ j i, (zeroAt i).im = 0 → 0 ≤ test j i)
    (fixedZero : ∀ i, Tendsto (fun j => test j i) atTop (𝓝 0))
    (negative : Tendsto Q atTop atBot) (R : ℝ) :
    ∃ z : ℂ, R < ‖z‖ ∧ z.im ≠ 0 ∧ H (-ε) z = 0 := by
  classical
  by_contra! h
  let A := (localFinite R).toFinset
  have hA (j : ℕ) : ∑ i ∈ A, test j i ≤ Q j := by
    rw [← (sumQ j).tsum_eq]
    apply Summable.sum_le_tsum A _ (sumQ j).summable
    intro i hi
    have hout : R < ‖zeroAt i‖ := by
      simpa [A,not_le] using hi
    apply positiveReal
    by_contra hn
    exact h (zeroAt i) hout hn (hzero i)
  have hfin : Tendsto (fun j => ∑ i ∈ A, test j i) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum A (fun i _ => fixedZero i)
  have lo : ∀ᶠ j in atTop, -1 < ∑ i ∈ A, test j i := hfin.eventually (lt_mem_nhds (by norm_num))
  obtain ⟨j,hj,hj'⟩ := (lo.and (negative.eventually_lt_atBot (-1))).exists
  linarith [hA j]

theorem phase_subsequence (a α : ℝ) (ha : 0<a) (j : ℕ) :
    Real.cos (Real.pi*α/2-((2*Real.pi*j+Real.pi*α/2)/a)*a) = 1 := by
  rw [div_mul_cancel₀ _ ha.ne', show Real.pi*α/2-(2*Real.pi*j+Real.pi*α/2) =
    -((j:ℝ)*(2*Real.pi)) by ring, Real.cos_neg]
  simp

theorem negative_of_normalized_limit {Q A : ℕ → ℝ} (C : ℝ) (hC : 0<C)
    (hA : Tendsto A atTop atTop) (hQ : Tendsto (fun j => Q j/A j) atTop (𝓝 (-C))) :
    Tendsto Q atTop atBot := by
  apply tendsto_atBot.mpr
  intro b
  filter_upwards [hQ.eventually_lt_const (show -C < -C/2 by linarith),
    hA.eventually_gt_atTop (0:ℝ),hA.eventually_ge_atTop (-2*b/C)] with j h h0 hb
  rw [div_lt_iff₀ h0] at h
  have hmul := (div_le_iff₀ hC).mp hb
  nlinarith

end Newman

import B2a
import WeilTest
import Mathlib.Analysis.Meromorphic.NormalForm

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

namespace RLang

private lemma order_linear (a s : ℂ) :
    meromorphicOrderAt (fun z : ℂ ↦ z-a) s = if s = a then 1 else 0 := by
  split_ifs with hs
  · subst s
    exact meromorphicOrderAt_id_sub_const
  · exact (MeromorphicNFAt.meromorphicOrderAt_eq_zero_iff
      (AnalyticAt.meromorphicNFAt (by fun_prop))).2 (sub_ne_zero.mpr hs)

/-- The complete divisor on the finite complex plane, including the pole. -/
theorem B2_order (s : ℂ) : meromorphicOrderAt B2.F s =
    if s = 3/4 then 1 else if s = 1 then -1 else 0 := by
  change meromorphicOrderAt (fun z : ℂ ↦ (z-(B2.beta : ℂ))/(z-1)) s = _
  have hb : (B2.beta : ℂ) = 3/4 := by norm_num [B2.beta]
  rw [hb]
  rw [fun_meromorphicOrderAt_div (by fun_prop) (by fun_prop), order_linear, order_linear]
  by_cases hz : s = 3/4
  · subst s
    norm_num
  · by_cases hp : s = 1
    · subst s
      norm_num
    · simp [hz, hp]

theorem B2_quadratic : Q B2.F g = -9/4096 := by
  classical
  let points : Finset ℂ := {3/4, 1}
  unfold Q
  rw [finsum_eq_sum_of_support_subset (s := points)]
  · have mid : (1:ℂ) - 3/4 = 1/4 := by norm_num
    have ref : conj (3/4 : ℂ) = 3/4 := by simp only [map_div₀, map_ofNat]
    norm_num [points, B2_order, pairedWeight, ref, mid, test_values.1,
      test_values.2.1, test_values.2.2.1, test_values.2.2.2]
  · intro s hs
    by_contra hn
    have off : s ≠ 3/4 ∧ s ≠ 1 := by simpa [points] using hn
    exact hs (by simp [B2_order, off.1, off.2])

/-- One positive continuous prime density generates the integer measure giving F.
Its meromorphic continuation has the stated divisor and fails the spectral Weil test. -/
theorem continuous_beurling_weil_witness :
    ∃ p : ℝ → ℝ, Continuous p ∧ (∀ t ≥ 0, 0 < p t) ∧
      let πm := B2.density p
      let ν := B2.sizes (B2.generated (B2.powers πm))
      IsLocallyFiniteMeasure πm ∧
      (∀ s : ℂ, 1 < s.re →
        Integrable (B2.mellinWeight s) ν ∧ Summable (fun k ↦ ‖B2.eulerTerm πm s k‖) ∧
        B2.mellin ν s = Complex.exp (∑' k, B2.eulerTerm πm s k) ∧ B2.mellin ν s = B2.F s) ∧
      (∀ x : ℝ, 1 ≤ x → ν (Icc 1 x) = ENNReal.ofReal (x/4+3/4)) ∧
      (∀ s, MeromorphicAt B2.F s) ∧
      (∀ s : ℂ, meromorphicOrderAt B2.F s =
        if s = 3/4 then 1 else if s = 1 then -1 else 0) ∧
      Admissible g ∧ (∀ s, G (autocorrelation g) s = G g s * conj (G g (1-conj s))) ∧
      Q B2.F g = -9/4096 ∧ Q B2.F g < 0 := by
  obtain ⟨p, hp, hpos, hloc, _, _, heuler, hcount, hmer, _⟩ :=
    B2.continuous_beurling_counterexample
  refine ⟨p, hp, hpos, hloc, ?_, hcount, hmer, B2_order, admissible_g,
    G_autocorrelation g_smooth.continuous g_compact, B2_quadratic, ?_⟩
  · intro s hs
    obtain ⟨hint, _, _, hsum, heq, hF⟩ := heuler s hs
    exact ⟨hint, hsum, heq, hF⟩
  · rw [B2_quadratic]
    norm_num

theorem B2_not_weilPositive : ¬ WeilPositive B2.F := by
  intro hp
  have hn := hp g admissible_g
  rw [B2_quadratic] at hn
  norm_num at hn

end RLang

#print axioms RLang.B2_order
#print axioms RLang.G_autocorrelation
#print axioms RLang.test_values
#print axioms RLang.B2_quadratic
#print axioms RLang.B2_not_weilPositive
#print axioms RLang.continuous_beurling_weil_witness

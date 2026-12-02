import PrimeNumberTheoremAnd.RectangleArgumentPrinciple
import ZeroCount

noncomputable section
set_option autoImplicit false
open Set Filter Complex MeasureTheory
open scoped Topology BigOperators Interval

namespace Ingham

/-- Weighted rectangle identity for a meromorphic function. The anchor outside the
rectangle preserves its logarithmic derivative's pole set. -/
theorem weighted_rectangle {f : ℂ → ℂ} {z w q : ℂ}
    (hx : z.re ≤ w.re) (hy : z.im ≤ w.im) (hq : q ∉ Rectangle z w)
    (hf : MeromorphicOn f (Rectangle z w))
    (hlog : MeromorphicOn (logDeriv f) (Rectangle z w))
    (hord : ∀ p ∈ Rectangle z w, meromorphicOrderAt f p ≠ ⊤)
    (hb : Disjoint (RectangleBorder z w) (MeromorphicOn.divisor f (Rectangle z w)).support) :
    RectangleIntegral' (fun s => (s-q) * logDeriv f s) z w =
      ∑ p ∈ (divisor_support_rectangle_finite f z w).toFinset,
        (p-q) * ((MeromorphicOn.divisor f (Rectangle z w) p : ℤ) : ℂ) := by
  classical
  let R := Rectangle z w
  let G : ℂ → ℂ := fun s => (s-q) * logDeriv f s
  have hG : MeromorphicOn G R := fun p hp =>
    ((analyticAt_id.sub analyticAt_const).meromorphicAt).mul (hlog p hp)
  have hsame (p : ℂ) (hp : p ∈ R) : meromorphicOrderAt G p = meromorphicOrderAt (logDeriv f) p :=
    meromorphicOrderAt_mul_of_ne_zero (analyticAt_id.sub analyticAt_const)
      (sub_ne_zero.mpr fun he => hq (he ▸ hp))
  have hset : R ∩ {p | meromorphicOrderAt G p < 0} = (MeromorphicOn.divisor f R).support := by
    rw [← logDeriv_poles_eq_divisor_support hf hlog hord]
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq]
    exact and_congr_right fun hp => by rw [hsame p hp]
  have hborder : Disjoint (RectangleBorder z w) {p | meromorphicOrderAt G p < 0} := by
    apply Set.disjoint_left.mpr
    intro p hp hh
    apply Set.disjoint_left.mp hb hp
    rw [← hset]
    exact ⟨rectangleBorder_subset_rectangle z w hp, hh⟩
  have hsimple : HasSimplePolesOn G R := fun p hp => (hsame p hp) ▸
    logDeriv_hasSimplePolesOn_of_meromorphicOrderAt_ne_top hf hlog hord p hp
  have hfinite := divisor_support_rectangle_finite f z w
  change RectangleIntegral' G z w = _
  rw [RectangleIntegral'_eq_sumResiduesIn hx hy hG hborder (hset.symm ▸ hfinite) hsimple]
  change sumResiduesIn G (R ∩ _) = _
  rw [hset, sumResiduesIn_eq_finset_of_finite hfinite]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hpR := (MeromorphicOn.divisor f R).supportWithinDomain (hfinite.mem_toFinset.mp hp)
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp (hord p hpR)
  have hlim := tendsto_mul_self_of_sub_principal_isBigO_one
    (logDeriv_sub_principal_isBigO_one_of_meromorphicOrderAt (hf p hpR) hn.symm)
  rw [MeromorphicOn.divisor_apply hf hpR, ← hn]
  apply residue_eq_of_tendsto
  have hlin : Tendsto (fun s : ℂ => s-q) (𝓝[≠] p) (𝓝 (p-q)) :=
    (continuousAt_id.sub continuousAt_const).continuousWithinAt
  simpa [G, mul_left_comm] using hlin.mul hlim

/-- Moving above T by any sufficiently small amount retains exactly the zeros
at height T and introduces no zeros on the new top edge. -/
theorem upper_edge_stable (a T : ℝ) :
    ∀ᶠ u in 𝓝[>] T, zeroRegion a u = zeroRegion a T ∧
      ∀ ρ ∈ zeroRegion a u, ρ.im < u := by
  have hsep : ∀ᶠ u in 𝓝[>] T, ∀ ρ ∈ zeroRegion a (T+1), T < ρ.im → u < ρ.im := by
    apply (zeroRegion_finite a (T+1)).eventually_all.mpr
    intro ρ _
    by_cases h : T < ρ.im
    · exact ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ hu _ => hu
    · exact Eventually.of_forall fun _ ht => (h ht).elim
  filter_upwards [hsep, (eventually_lt_nhds (show T < T+1 by linarith)).filter_mono
    nhdsWithin_le_nhds, self_mem_nhdsWithin] with u hgap hu hTu
  change T < u at hTu
  have hle {ρ : ℂ} (h : ρ ∈ zeroRegion a u) : ρ.im ≤ T := by
    by_contra! hn
    exact (not_lt_of_ge h.2.2.2) (hgap ρ ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans hu.le⟩ hn)
  exact ⟨Set.ext fun _ => ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,hle h⟩,
    fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.trans hTu.le⟩⟩,
    fun _ h => lt_of_le_of_lt (hle h) hTu⟩

end Ingham

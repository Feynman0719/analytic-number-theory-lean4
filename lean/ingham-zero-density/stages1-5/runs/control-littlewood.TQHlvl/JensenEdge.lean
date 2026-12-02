import Boundary
import Mathlib.Analysis.Complex.JensenFormula
noncomputable section
set_option autoImplicit false
open MeromorphicOn Set Complex Metric
open scoped BigOperators
namespace Ingham

/-- A disk test for a horizontal edge. The auxiliary analytic g vanishes on the real
axis at every crossing of Re f = 0 (e.g. the Schwarz reflection sum). -/
theorem edge_crossings_of_disk {g : ℂ → ℂ} {f : ℝ → ℂ} {a b r R M : ℝ}
    (hr : 0 < r) (hR : r < R) (hM : 1 ≤ M) (hw : b-a ≤ r)
    (hg : AnalyticOnNhd ℂ g (closedBall (b:ℂ) R)) (hc : g b ≠ 0)
    (hbound : ∀ z ∈ sphere (b:ℂ) R, ‖g z‖ ≤ M)
    (hzero : ∀ x ∈ Icc a b, (f x).re = 0 → g x = 0) :
    ∃ S : Finset ℝ, (∀ x ∈ Icc a b, (f x).re = 0 → x ∈ S) ∧
      (S.card : ℝ) ≤ Real.log (M / ‖g b‖) / Real.log (R/r) := by
  classical
  let D := MeromorphicOn.divisor g (closedBall (b:ℂ) r)
  have hg' : AnalyticOnNhd ℂ g (closedBall (b:ℂ) r) := hg.mono (closedBall_subset_closedBall hR.le)
  have hfin := D.finiteSupport (isCompact_closedBall ..)
  let Z := hfin.toFinset
  refine ⟨Z.image Complex.re,?_,?_⟩
  · intro x hx h
    apply Finset.mem_image.mpr
    refine ⟨(x:ℂ),hfin.mem_toFinset.mpr ?_,rfl⟩
    have hx' : (x:ℂ) ∈ closedBall (b:ℂ) r := by
      rw [mem_closedBall,dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hx.2)]
      linarith [hx.1]
    have hb : (b:ℂ) ∈ closedBall (b:ℂ) r := mem_closedBall_self hr.le
    have hn := hg'.analyticOrderAt_ne_top_of_isPreconnected
      (convex_closedBall (b:ℂ) r).isPreconnected hb hx'
      (by rw [(hg' _ hb).analyticOrderAt_eq_zero.mpr hc]; exact ENat.zero_ne_top)
    have hp := (hg' _ hx').analyticOrderAt_ne_zero.mpr (hzero x hx h)
    change MeromorphicOn.divisor g _ _ ≠ 0
    rw [AnalyticOnNhd.divisor_apply hg' hx']
    have hcast := Nat.cast_analyticOrderNatAt hn
    rw [← hcast] at hp ⊢
    simpa using hp
  · have hsum : (Z.card : ℤ) ≤ ∑ᶠ p, D p := by
      rw [finsum_eq_sum_of_support_subset (s := Z) (fun p => D p) (fun _ hp => hfin.mem_toFinset.mpr hp)]
      calc
        _ = ∑ _p ∈ Z, (1:ℤ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun p hp =>
          (show 0 < D p from lt_of_le_of_ne (AnalyticOnNhd.divisor_nonneg hg' p)
            (Ne.symm (hfin.mem_toFinset.mp hp)))
    have J := AnalyticOnNhd.sum_divisor_le (c := (b:ℂ)) (r := r) (R := R)
      (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr,abs_of_pos (hr.trans hR)]) hM
      (by simpa [abs_of_pos (hr.trans hR)] using hg) hc
      (by simpa [abs_of_pos (hr.trans hR)] using hbound)
    rw [abs_of_pos hr] at J
    exact le_trans (by exact_mod_cast Finset.card_image_le (f := Complex.re) (s := Z))
      (le_trans (show (Z.card : ℝ) ≤ _ by exact_mod_cast hsum) J)

end Ingham

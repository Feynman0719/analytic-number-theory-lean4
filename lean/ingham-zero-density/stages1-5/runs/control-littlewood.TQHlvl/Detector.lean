import WeightShift
noncomputable section
set_option autoImplicit false
open Complex Set MeromorphicOn
open scoped BigOperators
namespace Ingham

/-- The detector used in Ingham's argument with a holomorphic mollifier M. -/
def detector (M : ℂ → ℂ) (s : ℂ) := riemannZeta s * (M s * (2 - riemannZeta s * M s))

/-- A zeta zero enters the detector's divisor with at least its original multiplicity. -/
theorem detector_order {M : ℂ → ℂ} {p : ℂ} (hz : riemannZeta p = 0)
    (hM : AnalyticAt ℂ M p) (hn : analyticOrderAt (detector M) p ≠ ⊤) :
    analyticOrderNatAt riemannZeta p ≤ analyticOrderNatAt (detector M) p := by
  have hζ := analyticOn_riemannZeta p (fun h => riemannZeta_one_ne_zero (h ▸ hz))
  let g := fun s : ℂ => M s * (2 - riemannZeta s * M s)
  have hg : AnalyticAt ℂ g p := hM.mul (analyticAt_const.sub (hζ.mul hM))
  change analyticOrderAt (riemannZeta * g) p ≠ ⊤ at hn
  change _ ≤ analyticOrderNatAt (riemannZeta * g) p
  rw [analyticOrderNatAt_mul hζ hg (fun h => hn (analyticOrderAt_mul_eq_top_of_left h))
    (fun h => hn (analyticOrderAt_mul_eq_top_of_right h))]
  omega

/-- The count difference includes zeros exactly at T and omits those exactly at H.
This is the counting step of (32), before estimating the four edge integrals. -/
theorem detector_count {M : ℂ → ℂ} {a b H T σ : ℝ}
    (ha : a ≤ σ) (hb : 1 ≤ b) (hab : a ≤ b) (hH : 0 < H) (hT : H ≤ T)
    (hM : AnalyticOnNhd ℂ M (Rectangle ⟨a,H⟩ ⟨b,T⟩))
    (hn : ∀ p ∈ RectangleBorder ⟨a,H⟩ ⟨b,T⟩, detector M p ≠ 0) :
    ∃ B U : ℝ → ℂ, Matched (detector M) a b H T B U ∧
    (∀ x ∈ Icc a b, exp (B x) = detector M (x+H*I) ∧ exp (U x) = detector M (x+T*I)) ∧
    2*Real.pi*((σ-a)*((zeroCount σ T : ℝ) - zeroCount σ H)) ≤
      (∫ t in H..T, Real.log ‖detector M (a+t*I)‖) -
      (∫ t in H..T, Real.log ‖detector M (b+t*I)‖) +
      (∫ x in a..b, (U x).im) - ∫ x in a..b, (B x).im := by
  classical
  let z : ℂ := ⟨a,H⟩
  let w : ℂ := ⟨b,T⟩
  let R := Rectangle z w
  have reg {p : ℂ} (hp : p ∈ R) : p ≠ 1 := by
    intro he
    have ht := hp.2
    simp [he,z,w,uIcc_of_le hT] at ht
    linarith
  have hf : AnalyticOnNhd ℂ (detector M) R := by
    intro p hp
    have Z := analyticOn_riemannZeta p (reg hp)
    exact Z.mul ((hM p hp).mul (analyticAt_const.sub (Z.mul (hM p hp))))
  have hc : z ∈ RectangleBorder z w := Or.inl (Or.inl (Or.inl ⟨left_mem_uIcc, rfl⟩))
  have hconn : IsPreconnected R := by
    change IsPreconnected (Rectangle z w)
    rw [Rectangle, segment_reProdIm_segment_eq_convexHull]
    exact (convex_convexHull ..).isPreconnected
  have fin {p : ℂ} (hp : p ∈ R) : analyticOrderAt (detector M) p ≠ ⊤ :=
    hf.analyticOrderAt_ne_top_of_isPreconnected hconn (rectangleBorder_subset_rectangle z w hc) hp
      (by rw [(hf z (rectangleBorder_subset_rectangle z w hc)).analyticOrderAt_eq_zero.mpr (hn z hc)]; simp)
  have hord {p : ℂ} (hp : p ∈ R) : meromorphicOrderAt (detector M) p ≠ ⊤ := by
    rw [(hf p hp).meromorphicOrderAt_eq, ← Nat.cast_analyticOrderNatAt (fin hp)]
    simp
  obtain ⟨B,U,hm,he,eq⟩ := littlewood_formula hab hT hH hf (fun _ hp => hord hp) hn
  refine ⟨B,U,hm,he,eq.le.trans' ?_⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let Y := (zeroRegion_finite σ T).toFinset
  let X := (zeroRegion_finite σ H).toFinset
  let D := (divisor_support_rectangle_finite (detector M) z w).toFinset
  have sub : X ⊆ Y := fun p hp => by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (zeroRegion_finite σ H).mem_toFinset.mp hp
    exact (zeroRegion_finite σ T).mem_toFinset.mpr ⟨h₁,h₂,h₃,h₄.trans hT⟩
  have inside {p : ℂ} (hp : p ∈ Y \ X) : p ∈ R := by
    obtain ⟨hy,hx⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hz,hs,hpos,ht⟩ := (zeroRegion_finite σ T).mem_toFinset.mp hy
    have hlt : p.re < 1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
    have him : H < p.im := lt_of_not_ge fun h => hx ((zeroRegion_finite σ H).mem_toFinset.mpr ⟨hz,hs,hpos,h⟩)
    exact ⟨(uIcc_of_le hab).symm ▸ ⟨ha.trans hs,hlt.le.trans hb⟩,
      (uIcc_of_le hT).symm ▸ ⟨him.le,ht⟩⟩
  have div {p : ℂ} (hp : p ∈ R) : MeromorphicOn.divisor (detector M) R p =
      (analyticOrderNatAt (detector M) p : ℤ) := by
    rw [AnalyticOnNhd.divisor_apply hf hp, ← Nat.cast_analyticOrderNatAt (fin hp)]; simp
  have inc {p : ℂ} (hp : p ∈ Y \ X) :=
    detector_order ((zeroRegion_finite σ T).mem_toFinset.mp (Finset.mem_sdiff.mp hp).1).1 (hM p (inside hp)) (fin (inside hp))
  have sumdiff : (zeroCount σ T : ℝ) - zeroCount σ H =
      ∑ p ∈ Y \ X, (analyticOrderNatAt riemannZeta p : ℝ) := by
    simp only [zeroCount,Nat.cast_sum]
    exact (eq_sub_of_add_eq (Finset.sum_sdiff sub)).symm
  rw [sumdiff,Finset.mul_sum]
  change _ ≤ ∑ p ∈ D, (p.re-a)*((MeromorphicOn.divisor (detector M) R p : ℤ) : ℝ)
  apply le_trans (Finset.sum_le_sum (g := fun p : ℂ => (p.re-a)*((MeromorphicOn.divisor (detector M) R p : ℤ) : ℝ)) ?_)
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro p hp
      apply (divisor_support_rectangle_finite (detector M) z w).mem_toFinset.mpr
      change MeromorphicOn.divisor (detector M) R p ≠ 0
      rw [div (inside hp)]
      have hpz := ((zeroRegion_finite σ T).mem_toFinset.mp (Finset.mem_sdiff.mp hp).1).1
      exact_mod_cast ((multiplicity_spec hpz).1.trans_le (inc hp)).ne'
    · intro p hp _
      have hpr := (MeromorphicOn.divisor (detector M) R).supportWithinDomain ((divisor_support_rectangle_finite (detector M) z w).mem_toFinset.mp hp)
      have hx : p.re ∈ Icc a b := (uIcc_of_le hab) ▸ hpr.1
      exact mul_nonneg (sub_nonneg.mpr hx.1) (by exact_mod_cast AnalyticOnNhd.divisor_nonneg hf p)
  · intro p hp
    have hs := ((zeroRegion_finite σ T).mem_toFinset.mp (Finset.mem_sdiff.mp hp).1).2.1
    rw [div (inside hp)]
    exact mul_le_mul (by linarith) (by exact_mod_cast inc hp) (by positivity) (by linarith)
end Ingham

import Formula
noncomputable section
set_option autoImplicit false
open Set Filter Complex MeasureTheory
open scoped Interval Topology BigOperators
namespace Ingham

/-- One common perturbation moves the left and upper sides outward and the bottom up.
Every counted zero lies strictly inside the perturbed rectangle. -/
theorem good_rectangles {σ T : ℝ} (hσ : σ ≤ 1) (hT : 0 < T) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      let z : ℂ := ⟨σ-e,e⟩
      let w : ℂ := ⟨2,T+e⟩
      (∀ p ∈ RectangleBorder z w, riemannZeta p ≠ 0) ∧
      Rectangle z w ∩ riemannZetaZeros = zeroRegion σ T := by
  let S := zeroRegion (σ-1) (T+1)
  have hh : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ p ∈ S, e < p.im ∧
      (p.re < σ → e < σ-p.re) ∧ (T < p.im → e < p.im-T) := by
    apply (zeroRegion_finite (σ-1) (T+1)).eventually_all.mpr
    intro p hp
    have small {d : ℝ} (hd : 0 < d) : ∀ᶠ e in 𝓝[>] (0:ℝ), e < d :=
      (eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds
    apply (small hp.2.2.1).and
    apply Eventually.and
    · by_cases h : p.re < σ
      · exact (small (sub_pos.mpr h)).mono fun _ he _ => he
      · exact Eventually.of_forall fun _ hx => (h hx).elim
    · by_cases h : T < p.im
      · exact (small (sub_pos.mpr h)).mono fun _ he _ => he
      · exact Eventually.of_forall fun _ hx => (h hx).elim
  filter_upwards [hh,(eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with e hall he1 he0
  change 0 < e at he0
  have hx : σ-e ≤ 2 := by linarith
  have hy : e ≤ T+e := by linarith
  have hc {p : ℂ} (hz : riemannZeta p = 0)
      (h : p ∈ Rectangle ⟨σ-e,e⟩ ⟨2,T+e⟩) :
      σ ≤ p.re ∧ p.re < 2 ∧ e < p.im ∧ p.im ≤ T := by
    rw [Rectangle,mem_reProdIm,uIcc_of_le hx,uIcc_of_le hy] at h
    obtain ⟨⟨h1,_⟩,h3,h4⟩ := h
    obtain ⟨hd,hl,ht⟩ := hall p ⟨hz, by linarith, by linarith, by linarith⟩
    have hrt : p.re < 1 := lt_of_not_ge fun hg => riemannZeta_ne_zero_of_one_le_re hg hz
    exact ⟨by by_contra! hn; linarith [hl hn], by linarith, hd,
      by by_contra! hn; linarith [ht hn]⟩
  constructor
  · intro p hp hz
    obtain ⟨h1,h2,h3,h4⟩ := hc hz (rectangleBorder_subset_rectangle _ _ hp)
    simp only [RectangleBorder,mem_union,mem_reProdIm,mem_singleton_iff] at hp
    rcases hp with (((h|h)|h)|h)
    · linarith [h.2]
    · linarith [h.1]
    · linarith [h.2]
    · linarith [h.1]
  · ext p
    constructor
    · rintro ⟨hp,hz⟩
      obtain ⟨hr,_,hi,ht⟩ := hc hz hp
      exact ⟨hz,hr,he0.trans hi,ht⟩
    · rintro ⟨hz,hr,hi,ht⟩
      obtain ⟨hd,_,_⟩ := hall p ⟨hz,by linarith,hi,by linarith⟩
      have hrt : p.re < 1 := lt_of_not_ge fun hg => riemannZeta_ne_zero_of_one_le_re hg hz
      refine ⟨?_,hz⟩
      rw [Rectangle,mem_reProdIm,uIcc_of_le hx,uIcc_of_le hy]
      exact ⟨⟨by linarith,by linarith⟩,hd.le,by linarith⟩

private theorem zeta_order {p : ℂ} (hp : p ≠ 1) :
    meromorphicOrderAt riemannZeta p = ((analyticOrderNatAt riemannZeta p : ℤ) : WithTop ℤ) := by
  have ha := analyticOn_riemannZeta p hp
  rw [ha.meromorphicOrderAt_eq]
  by_cases hz : riemannZeta p = 0
  · rw [← (multiplicity_spec hz).2]
    simp
  · simp [ha.analyticOrderAt_eq_zero.mpr hz,analyticOrderNatAt]

theorem zeta_littlewood {σ T : ℝ} (hσ : σ ≤ 1) (hT : 0 < T) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∃ B U : ℝ → ℂ, Matched riemannZeta (σ-e) 2 e (T+e) B U ∧
      (∀ x ∈ Icc (σ-e) 2, exp (B x) = riemannZeta (x+e*I) ∧
        exp (U x) = riemannZeta (x+(T+e)*I)) ∧
      2*Real.pi*(∑ p ∈ (zeroRegion_finite σ T).toFinset,
        (p.re-(σ-e)) * (analyticOrderNatAt riemannZeta p : ℝ)) =
      (∫ t in e..(T+e), Real.log ‖riemannZeta ((σ-e:ℝ)+t*I)‖) -
      (∫ t in e..(T+e), Real.log ‖riemannZeta (2+t*I)‖) +
      (∫ x in (σ-e)..2, (U x).im) - ∫ x in (σ-e)..2, (B x).im := by
  filter_upwards [good_rectangles hσ hT,self_mem_nhdsWithin] with e hg he
  change 0 < e at he
  let z : ℂ := ⟨σ-e,e⟩
  let w : ℂ := ⟨2,T+e⟩
  let R := Rectangle z w
  have hy : e ≤ T+e := by linarith
  have hreg {p : ℂ} (hp : p ∈ R) : p ≠ 1 := by
    rintro rfl
    have hh := hp.2
    simp [z,w,uIcc_of_le hy,not_le_of_gt he] at hh
  have hf : AnalyticOnNhd ℂ riemannZeta R := fun _ hp => analyticOn_riemannZeta _ (hreg hp)
  have hord : ∀ p ∈ R, meromorphicOrderAt riemannZeta p ≠ ⊤ := fun p hp => by
    rw [zeta_order (hreg hp)]; simp
  obtain ⟨B,U,hM,hBU,H⟩ := littlewood_formula (by linarith : σ-e ≤ 2)
    hy he hf hord hg.1
  refine ⟨B,U,hM,by simpa only [ofReal_add] using hBU,?_⟩
  have hd {p : ℂ} (hp : p ∈ R) : MeromorphicOn.divisor riemannZeta R p =
      (analyticOrderNatAt riemannZeta p : ℤ) := by
    rw [MeromorphicOn.divisor_apply hf.meromorphicOn hp,zeta_order (hreg hp)]; simp
  have hS : (divisor_support_rectangle_finite riemannZeta z w).toFinset =
      (zeroRegion_finite σ T).toFinset := by
    ext p
    simp only [Finite.mem_toFinset,← hg.2,mem_inter_iff,mem_riemannZetaZeros]
    constructor
    · intro hp
      have hR := (MeromorphicOn.divisor riemannZeta R).supportWithinDomain hp
      refine ⟨hR,apply_eq_zero_of_analyticOrderNatAt_ne_zero fun hh => ?_⟩
      exact hp (by rw [hd hR,hh]; simp)
    · rintro ⟨hp,hz⟩
      change MeromorphicOn.divisor riemannZeta R p ≠ 0
      rw [hd hp]; exact_mod_cast (multiplicity_spec hz).1.ne'
  change 2*Real.pi*(∑ p ∈ (divisor_support_rectangle_finite riemannZeta z w).toFinset,
    (p.re-(σ-e)) * ((MeromorphicOn.divisor riemannZeta R p : ℤ) : ℝ)) = _ at H
  rw [hS] at H
  convert H using 2
  apply Finset.sum_congr rfl
  intro p hp
  have hR : p ∈ R ∩ riemannZetaZeros := hg.2.symm ▸ ((zeroRegion_finite σ T).mem_toFinset.mp hp)
  rw [hd hR.1]; norm_cast
end Ingham

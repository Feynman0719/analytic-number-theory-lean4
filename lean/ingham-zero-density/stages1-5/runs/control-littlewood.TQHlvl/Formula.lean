import Branch
noncomputable section
set_option autoImplicit false
open Set Complex MeasureTheory
open scoped Interval Topology BigOperators
namespace Ingham

private theorem log_along {a b t₀ : ℝ} {f : ℂ → ℂ} {p : ℝ → ℂ} {v l : ℂ}
    (hab : a ≤ b) (ht : t₀ ∈ Icc a b) (hl : exp l = f (p t₀))
    (hp : ∀ x, HasDerivAt p v x)
    (hf : ∀ x ∈ Icc a b, AnalyticAt ℂ f (p x) ∧ f (p x) ≠ 0) :
    ∃ L : ℝ → ℂ, L t₀ = l ∧ ∀ x ∈ Icc a b,
      HasDerivAt L (v * logDeriv f (p x)) x ∧ exp (L x) = f (p x) := by
  apply edge_log_exists hab ht hl
  · intro x hx
    obtain ⟨ha,hn⟩ := hf x hx
    have H := ha.differentiableAt.hasDerivAt.scomp x (hp x)
    convert H using 1
    all_goals try rfl
    simp only [logDeriv_apply, smul_eq_mul]; field_simp
  · intro x hx
    obtain ⟨ha,hn⟩ := hf x hx
    exact (continuousAt_const.mul (((ha.deriv.div ha hn).continuousAt).comp (hp x).continuousAt)).continuousWithinAt

private theorem real_log {z w : ℂ} (h : exp z = w) : z.re = Real.log ‖w‖ := by
  rw [← h, norm_exp, Real.log_exp]

/-- The two continuous logarithms are joined by one continuous logarithm on the right. -/
def Matched (f : ℂ → ℂ) (a b u v : ℝ) (B U : ℝ → ℂ) : Prop :=
  ContinuousOn B (Icc a b) ∧ ContinuousOn U (Icc a b) ∧
    ∃ R : ℝ → ℂ, ContinuousOn R (Icc u v) ∧ B b = R u ∧ U b = R v ∧
      ∀ t ∈ Icc u v, exp (R t) = f (b+t*I)

/-- The horizontal phases are continued through the right edge. They need not be
principal arguments on the horizontal sides. -/
theorem littlewood_formula {f : ℂ → ℂ} {a b u v : ℝ}
    (hab : a ≤ b) (huv : u ≤ v) (hu : 0 < u)
    (hf : AnalyticOnNhd ℂ f (Rectangle ⟨a,u⟩ ⟨b,v⟩))
    (hord : ∀ p ∈ Rectangle ⟨a,u⟩ ⟨b,v⟩, meromorphicOrderAt f p ≠ ⊤)
    (hn : ∀ p ∈ RectangleBorder ⟨a,u⟩ ⟨b,v⟩, f p ≠ 0) :
    ∃ B U : ℝ → ℂ, Matched f a b u v B U ∧
      (∀ x ∈ Icc a b, exp (B x) = f (x + u*I) ∧ exp (U x) = f (x + v*I)) ∧
      (2 * Real.pi) * (∑ p ∈ (divisor_support_rectangle_finite f ⟨a,u⟩ ⟨b,v⟩).toFinset,
        (p.re - a) * ((MeromorphicOn.divisor f (Rectangle ⟨a,u⟩ ⟨b,v⟩) p : ℤ) : ℝ)) =
      (∫ t in u..v, Real.log ‖f (a + t*I)‖) - (∫ t in u..v, Real.log ‖f (b + t*I)‖) +
      (∫ x in a..b, (U x).im) - ∫ x in a..b, (B x).im := by
  let z : ℂ := ⟨a,u⟩
  let w : ℂ := ⟨b,v⟩
  have edge {p : ℂ} (hm : p ∈ RectangleBorder z w) :=
    And.intro (hf p (rectangleBorder_subset_rectangle z w hm)) (hn p hm)
  have bot (x : ℝ) (hx : x ∈ Icc a b) : (x + u*I : ℂ) ∈ RectangleBorder z w := by
    exact Or.inl (Or.inl (Or.inl (by simpa [Complex.mem_reProdIm,z,w,uIcc_of_le hab] using hx)))
  have top (x : ℝ) (hx : x ∈ Icc a b) : (x + v*I : ℂ) ∈ RectangleBorder z w := by
    exact Or.inl (Or.inr (by simpa [Complex.mem_reProdIm,z,w,uIcc_of_le hab] using hx))
  have left (t : ℝ) (ht : t ∈ Icc u v) : (a + t*I : ℂ) ∈ RectangleBorder z w := by
    exact Or.inl (Or.inl (Or.inr (by simpa [Complex.mem_reProdIm,z,w,uIcc_of_le huv] using ht)))
  have right (t : ℝ) (ht : t ∈ Icc u v) : (b + t*I : ℂ) ∈ RectangleBorder z w := by
    exact Or.inr (by simpa [Complex.mem_reProdIm,z,w,uIcc_of_le huv] using ht)
  have hh (y x : ℝ) : HasDerivAt (fun x : ℝ => (x:ℂ)+y*I) 1 x := by
    simpa using Complex.ofRealCLM.hasDerivAt.add_const ((y:ℂ)*I)
  have hv (x t : ℝ) : HasDerivAt (fun t : ℝ => (x:ℂ)+t*I) I t := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const I).const_add (x:ℂ)
  obtain ⟨B,_,hB⟩ := log_along hab (left_mem_Icc.mpr hab)
    (exp_log (edge (bot a ⟨le_rfl,hab⟩)).2) (hh u) (fun x hx => edge (bot x hx))
  obtain ⟨R,hbr,hR⟩ := log_along huv (left_mem_Icc.mpr huv)
    (hB b ⟨hab,le_rfl⟩).2 (hv b) (fun t ht => edge (right t ht))
  obtain ⟨U,htr,hU⟩ := log_along hab (right_mem_Icc.mpr hab)
    (hR v ⟨huv,le_rfl⟩).2 (hh v) (fun x hx => edge (top x hx))
  obtain ⟨L,htl,hL⟩ := log_along huv (right_mem_Icc.mpr huv)
    (hU a ⟨le_rfl,hab⟩).2 (hv a) (fun t ht => edge (left t ht))
  have hc : ContinuousOn (logDeriv f) (RectangleBorder z w) := fun p hp =>
    ((edge hp).1.deriv.div (edge hp).1 (edge hp).2).continuousAt.continuousWithinAt
  have H := rectangle_edge_identity (logDeriv f) a b u v B U L R
    (fun x hx => by simpa using (hB x (uIcc_of_le hab ▸ hx)).1)
    (fun x hx => by simpa using (hU x (uIcc_of_le hab ▸ hx)).1)
    (fun t ht => (hL t (uIcc_of_le huv ▸ ht)).1)
    (fun t ht => (hR t (uIcc_of_le huv ▸ ht)).1)
    hc.rectangleBorder_integrable hbr.symm htr htl.symm
    ((real_log (hB a ⟨le_rfl,hab⟩).2).trans (real_log (hL u ⟨le_rfl,huv⟩).2).symm)
  have hq : (a:ℂ) ∉ Rectangle z w := by
    intro hm
    have hy := hm.2
    simp [z,w,uIcc_of_le huv, not_le_of_gt hu] at hy
  have hm := hf.meromorphicOn
  have hlog : MeromorphicOn (logDeriv f) (Rectangle z w) := fun p hp =>
    (hm p hp).deriv.div (hm p hp)
  have hb : Disjoint (RectangleBorder z w) (MeromorphicOn.divisor f (Rectangle z w)).support := by
    apply Set.disjoint_left.mpr
    intro p hp
    have hm' : MeromorphicOn f (Rectangle z w) := hm
    simp only [Function.mem_support, not_not]
    rw [MeromorphicOn.divisor_apply hm' (rectangleBorder_subset_rectangle z w hp)]
    simp [
      (edge hp).1.meromorphicOrderAt_eq, (edge hp).1.analyticOrderAt_eq_zero.mpr (hn p hp)]
  have W := weighted_rectangle (f := f) (z := z) (w := w) hab huv hq hm hlog hord hb
  change (1 / (2 * Real.pi * I) : ℂ) * _ = _ at W
  have hne : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  rw [one_div, inv_mul_eq_iff_eq_mul₀ hne] at W
  rw [W] at H
  refine ⟨B,U,⟨fun x hx => (hB x hx).1.continuousAt.continuousWithinAt,
    fun x hx => (hU x hx).1.continuousAt.continuousWithinAt, R,
    fun t ht => (hR t ht).1.continuousAt.continuousWithinAt,hbr.symm,htr,fun t ht => (hR t ht).2⟩,fun x hx => ⟨(hB x hx).2,(hU x hx).2⟩, ?_⟩
  have convV (A : ℝ → ℂ) (x : ℝ) (h : ∀ t ∈ Icc u v, exp (A t) = f (x + t*I)) :
      (∫ t in u..v, (A t).re) = ∫ t in u..v, Real.log ‖f (x+t*I)‖ :=
    intervalIntegral.integral_congr fun t ht => real_log (h t (uIcc_of_le huv ▸ ht))
  rw [convV L a (fun t ht => (hL t ht).2),convV R b (fun t ht => (hR t ht).2)] at H
  simpa [Complex.mul_im, Complex.mul_re, z, w] using H

end Ingham

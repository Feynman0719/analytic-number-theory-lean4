import Littlewood

noncomputable section
set_option autoImplicit false
open Set Filter Complex MeasureTheory
open scoped Interval Topology BigOperators

namespace Ingham

private theorem horizontal_parts (L F : ℝ → ℂ) (a b y : ℝ) (q : ℂ)
    (h : ∀ x ∈ [[a,b]], HasDerivAt L (F x) x)
    (hi : IntervalIntegrable F volume a b) :
    (∫ x in a..b, (x + y*I - q) * F x) =
    (b + y*I - q) * L b - (a + y*I - q) * L a - ∫ x in a..b, L x := by
  have hu (x : ℝ) : HasDerivAt (fun x : ℝ => (x : ℂ) + y*I - q) 1 x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y:ℂ)*I) |>.sub_const q
  simpa using intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun x _ => hu x) h (intervalIntegrable_const : IntervalIntegrable (fun _ => (1:ℂ)) volume a b) hi

private theorem vertical_parts (L F : ℝ → ℂ) (u v x : ℝ) (q : ℂ)
    (h : ∀ t ∈ [[u,v]], HasDerivAt L (I * F t) t)
    (hi : IntervalIntegrable F volume u v) :
    I * (∫ t in u..v, (x + t*I - q) * F t) =
    (x + v*I - q) * L v - (x + u*I - q) * L u - I * ∫ t in u..v, L t := by
  have hu (t : ℝ) : HasDerivAt (fun t : ℝ => (x : ℂ) + t*I - q) I t := by
    simpa using (((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (x:ℂ)).sub_const q
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun t (_ : t ∈ [[u,v]]) => hu t) h
    (intervalIntegrable_const : IntervalIntegrable (fun _ => I) volume u v) (hi.const_mul I)
  simp_rw [mul_left_comm (_ + _ * I - q) I, intervalIntegral.integral_const_mul] at H
  exact H

/-- Four-edge integration by parts. The three matched corners transport the same log;
at the remaining corner equality of real parts suffices because q.re = a. -/
theorem rectangle_edge_identity (F : ℂ → ℂ) (a b u v : ℝ)
    (B U L R : ℝ → ℂ)
    (hB : ∀ x ∈ [[a,b]], HasDerivAt B (F (x + u*I)) x)
    (hU : ∀ x ∈ [[a,b]], HasDerivAt U (F (x + v*I)) x)
    (hL : ∀ t ∈ [[u,v]], HasDerivAt L (I * F (a + t*I)) t)
    (hR : ∀ t ∈ [[u,v]], HasDerivAt R (I * F (b + t*I)) t)
    (hi : RectangleBorderIntegrable F ⟨a,u⟩ ⟨b,v⟩)
    (hbr : B b = R u) (htr : U b = R v) (htl : U a = L v) (hbl : (B a).re = (L u).re) :
    (RectangleIntegral (fun s => (s - a) * F s) ⟨a,u⟩ ⟨b,v⟩).im =
    (∫ t in u..v, (L t).re) - (∫ t in u..v, (R t).re) +
      (∫ x in a..b, (U x).im) - ∫ x in a..b, (B x).im := by
  obtain ⟨iB,iU,iR,iL⟩ := hi
  change ((∫ x in a..b, (x + u*I - a)*F (x + u*I)) -
    (∫ x in a..b, (x + v*I - a)*F (x + v*I)) +
    I * (∫ t in u..v, (b + t*I - a)*F (b + t*I)) -
    I * (∫ t in u..v, (a + t*I - a)*F (a + t*I))).im = _
  rw [horizontal_parts _ _ _ _ _ _ hB iB, horizontal_parts _ _ _ _ _ _ hU iU,
    vertical_parts _ _ _ _ _ _ hR iR, vertical_parts _ _ _ _ _ _ hL iL,hbr,htr,htl]
  have intg {f g : ℝ → ℂ} {p q : ℝ} (h : ∀ x ∈ [[p,q]], HasDerivAt f (g x) x) :
      IntervalIntegrable f volume p q :=
    (show ContinuousOn f [[p,q]] from fun x hx => (h x hx).continuousAt.continuousWithinAt).intervalIntegrable
  rw [show (∫ t in u..v, (L t).re) = (∫ t in u..v, L t).re from
      reCLM.intervalIntegral_comp_comm (intg hL),
    show (∫ t in u..v, (R t).re) = (∫ t in u..v, R t).re from
      reCLM.intervalIntegral_comp_comm (intg hR),
    show (∫ x in a..b, (U x).im) = (∫ x in a..b, U x).im from
      imCLM.intervalIntegral_comp_comm (intg hU),
    show (∫ x in a..b, (B x).im) = (∫ x in a..b, B x).im from
      imCLM.intervalIntegral_comp_comm (intg hB)]
  simp [mul_im, mul_re, hbl]
  ring

theorem horizontal_error_bound {a b M : ℝ} {U B : ℝ → ℝ}
    (hU : IntervalIntegrable U volume a b) (hB : IntervalIntegrable B volume a b)
    (h : ∀ x ∈ Set.uIoc a b, |U x - B x| ≤ M) :
    |(∫ x in a..b, U x) - ∫ x in a..b, B x| ≤ M * |b-a| := by
  rw [← intervalIntegral.integral_sub hU hB]
  exact intervalIntegral.norm_integral_le_of_norm_le_const (f := fun x => U x - B x) h

end Ingham

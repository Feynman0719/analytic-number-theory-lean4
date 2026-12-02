import Edges
noncomputable section
set_option autoImplicit false
open Set Complex MeasureTheory
open scoped Interval Topology
namespace Ingham
/-- Lift the logarithm along one edge, from either endpoint, with its prescribed value. -/
theorem edge_log_exists {a b t₀ : ℝ} {f Q : ℝ → ℂ} {l : ℂ}
    (hab : a ≤ b) (ht : t₀ ∈ Icc a b) (hl : exp l = f t₀)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (Q x * f x) x)
    (hc : ContinuousOn Q (Icc a b)) :
    ∃ L : ℝ → ℂ, L t₀ = l ∧ ∀ x ∈ Icc a b, HasDerivAt L (Q x) x ∧ exp (L x) = f x := by
  let q := fun x : ℝ => Q (projIcc a b hab x)
  have hq : Continuous q := (continuousOn_iff_continuous_domRestrict.mp hc).comp continuous_projIcc
  let L := fun x : ℝ => l + ∫ y in t₀..x, q y
  have hstart : L t₀ = l := by simp [L]
  have hder {x : ℝ} (hx : x ∈ Icc a b) : HasDerivAt L (Q x) x := by
    have H := (intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable t₀ x)
      (hq.stronglyMeasurableAtFilter _ _) hq.continuousAt).const_add l
    simpa only [q, projIcc_of_mem hab hx] using H
  refine ⟨L,hstart,fun x hx => ⟨hder hx, ?_⟩⟩
  have zero (y : ℝ) (hy : y ∈ [[t₀,x]]) :
      HasDerivAt (fun t => exp (-(L t)) * f t) 0 y := by
    have hy' := (uIcc_subset_Icc ht hx) hy
    convert (((hder hy').neg.cexp).mul (hd y hy')) using 1; ring
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt zero intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, hstart, ← hl, Complex.exp_neg,
    inv_mul_cancel₀ (Complex.exp_ne_zero l)] at H
  have hh : (exp (L x))⁻¹ * f x = 1 := by linear_combination -H
  exact (inv_mul_eq_one₀ (exp_ne_zero _)).mp hh
end Ingham

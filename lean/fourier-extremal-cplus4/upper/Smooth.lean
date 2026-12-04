import Inverse
import Support
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.Deriv.Shift
open MeasureTheory Real Set Function
noncomputable section
namespace SplineGap
set_option maxHeartbeats 1500000 in
theorem splineDiff (n : ℕ) (x : ℝ) : HasDerivAt (spline (n+2))
    (spline (n+1) (x+1/2) - spline (n+1) (x-1/2)) x := by
  let f := spline (n+1)
  let A := fun u : ℝ => ∫ t in (0:ℝ)..u, f t
  have hc : Continuous f := splineContinuous n
  have d (y : ℝ) : HasDerivAt A (f y) y := intervalIntegral.integral_hasDerivAt_right
    (hc.intervalIntegrable _ _) hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : spline (n+2) = fun y => A (y+1/2)-A (y-1/2) := by
    ext y
    rw [splineWindow]
    exact (intervalIntegral.integral_interval_sub_left (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  rw [he]
  simpa [Function.comp_def,Pi.sub_def,f] using ((d (x+1/2)).comp x ((hasDerivAt_id x).add_const (1/2))).sub
    ((d (x-1/2)).comp x ((hasDerivAt_id x).sub_const (1/2)))
theorem splineC1 (n : ℕ) : ContDiff ℝ 1 (spline (n+2)) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun x => (splineDiff n x).differentiableAt,?_⟩
  have he := funext fun x => (splineDiff n x).deriv
  rw [he]
  exact ((splineContinuous n).comp (continuous_id.add continuous_const)).sub
    ((splineContinuous n).comp (continuous_id.sub continuous_const))
theorem splineC2 (n : ℕ) : ContDiff ℝ 2 (spline (n+3)) := by
  apply (contDiff_succ_iff_deriv (n := 1)).mpr
  refine ⟨fun x => (splineDiff (n+1) x).differentiableAt,by simp,?_⟩
  change ContDiff ℝ 1 (fun x => deriv (spline (n+1+2)) x)
  rw [funext fun x => (splineDiff (n+1) x).deriv]
  exact ((splineC1 n).comp (contDiff_id.add contDiff_const)).sub
    ((splineC1 n).comp (contDiff_id.sub contDiff_const))
theorem W_C2 : ContDiff ℝ 2 W := by
  have h (l : List (ℤ × ℤ)) : ContDiff ℝ 2 (fun t => (l.map (fun a => weight a t)).sum) := by
    induction l with
    | nil => exact contDiff_const
    | cons a l ih => exact (contDiff_const.mul ((splineC2 10).comp ((contDiff_const.mul contDiff_id).sub contDiff_const))).add ih
  exact h terms
theorem W1continuous : Continuous (deriv W) := W_C2.continuous_deriv (by decide)
theorem W2continuous : Continuous (deriv (deriv W)) :=
  ((contDiff_succ_iff_deriv (n := 1)).mp W_C2).2.2.continuous_deriv (by decide)

theorem W1odd (t : ℝ) : deriv W (-t) = -deriv W t := by
  have h := deriv_comp_neg W t
  simp_rw [W_even] at h
  linarith
theorem W2even (t : ℝ) : deriv (deriv W) (-t) = deriv (deriv W) t := by
  have h := deriv_comp_neg (deriv W) t
  simp_rw [W1odd] at h
  simpa using h.symm
def radius : ℝ := 163/28
theorem W1support : support (deriv W) ⊆ Icc (-radius) radius :=
  support_deriv_subset.trans (closure_minimal W_support isClosed_Icc)
theorem W2support : support (deriv (deriv W)) ⊆ Icc (-radius) radius :=
  support_deriv_subset.trans (closure_minimal W1support isClosed_Icc)
end SplineGap

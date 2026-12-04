import DualGeometry
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic
open Set
noncomputable section
namespace CMQR
theorem scalarInterpolation {f v acc : ℝ → ℝ} {M a b s : ℝ}
    (df : ∀ x, HasDerivAt f (v x) x) (dv : ∀ x, HasDerivAt v (acc x) x)
    (bound : ∀ x, -M≤acc x) (hM : 0≤M) (hs : 0≤s) (ht : s≤1) :
    f ((1-s)*a+s*b) ≤ (1-s)*f a+s*f b+M*(b-a)^2/8 := by
  let g := fun x => f x+M*x^2/2
  let w := fun x => v x+M*x
  have dg (x : ℝ) : HasDerivAt g (w x) x := by
    convert (df x).add ((((hasDerivAt_id x).pow 2).const_mul M).div_const 2) using 1 <;> simp [g,w,Pi.add_def]; ring
  have dw (x : ℝ) : HasDerivAt w (acc x+M) x := by
    simpa [w,Pi.add_def] using! (dv x).add ((hasDerivAt_id x).const_mul M)
  have cv : ConvexOn ℝ univ g := convexOn_of_hasDerivWithinAt2_nonneg convex_univ
    ((continuous_iff_continuousAt.mpr fun x => (dg x).continuousAt).continuousOn)
    (fun x _ => (dg x).hasDerivWithinAt) (fun x _ => (dw x).hasDerivWithinAt)
    (fun x _ => by linarith [bound x])
  have h := cv.2 (mem_univ a) (mem_univ b) (sub_nonneg.mpr ht) hs (by ring)
  simp only [smul_eq_mul,g] at h
  nlinarith only [h,mul_nonneg hM (mul_nonneg (sq_nonneg (b-a)) (sq_nonneg (2*s-1)))]
end CMQR

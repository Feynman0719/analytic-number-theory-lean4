import W8BernsteinCheck
import TailData
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic

namespace PrimeTail
open W8Bernstein

/-- Clenshaw's recurrence, maintaining two adjacent suffixes. -/
def clenshaw : List ℤ → List ℤ × List ℤ
  | [] => ([],[])
  | a :: cs =>
    let (u,v) := clenshaw cs
    (add [a] (add (mulLinear 0 2 u) (scale (-1) v)),u)

def trigPoly : List ℤ → List ℤ
  | [] => []
  | a :: cs =>
    let (u,v) := clenshaw cs
    add [a] (add (mulLinear 0 1 u) (scale (-1) v))

noncomputable def trigSum (cs : List ℤ) (t : ℝ) (n : ℕ) : ℝ :=
  match cs with
  | [] => 0
  | a :: as => a * Real.cos (n*t) + trigSum as t (n+1)

theorem clenshaw_formula (cs : List ℤ) (t : ℝ) (n : ℕ) :
    trigSum cs t (n+1) =
    Real.cos ((n+1:ℕ)*t)*eval (clenshaw cs).1 (Real.cos t) -
    Real.cos (n*t)*eval (clenshaw cs).2 (Real.cos t) := by
  induction cs generalizing n with
  | nil => simp [clenshaw, trigSum, eval]
  | cons c cs ih =>
    simp only [trigSum,clenshaw,eval_add,eval_scale,eval_linear,eval,Int.cast_one,
      Int.cast_zero,Int.cast_neg,Int.cast_ofNat,Int.reduceNeg]
    rw [ih (n+1)]
    push_cast
    have h := Real.cos_add ((n+1)*t) t
    have h' := Real.cos_sub ((n+1)*t) t
    rw [show (n+1)*t-t = n*t by ring] at h'
    rw [show ((n:ℝ)+1+1)*t = (n+1)*t+t by ring, h]
    linear_combination eval (clenshaw cs).1 (Real.cos t) * h'

theorem trigPoly_eval (cs : List ℤ) (t : ℝ) :
    eval (trigPoly cs) (Real.cos t) = trigSum cs t 0 := by
  cases cs with
  | nil => rfl
  | cons a cs =>
    simp [trigPoly,trigSum,clenshaw_formula cs t 0,eval,eval_add,eval_scale,eval_linear]
    ring
end PrimeTail

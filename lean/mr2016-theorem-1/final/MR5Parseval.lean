import MR3MellinMean
import MR5Frequency
import Mathlib.Data.Nat.Pairing

noncomputable section
set_option autoImplicit false
open Finset Set Filter MeasureTheory Complex
namespace MR2016

def causalKernel (u x : ℝ) : ℂ := ((if u<x then Real.exp (u-x) else 0 : ℝ):ℂ)
def oscillation (t u : ℝ) : ℂ := Complex.exp ((-(t*u):ℝ)*I)

private lemma finite_parseval (S : Finset ℕ) (b : ℕ → ℂ) (u : ℕ → ℝ) :
    2*(∫ x : ℝ, ‖∑ n ∈ S, b n*causalKernel (u n) x‖^2) =
      ∫ t : ℝ, ‖∑ n ∈ S,b n*oscillation t (u n)‖^2*cauchyWeight t := by
  classical
  let a := fun n => if n∈S then b n else 0
  have sum {g : ℕ → ℂ} : (∑' n,a n*g n)=∑ n ∈ S,b n*g n := by
    rw [tsum_eq_sum (s := S) (fun n hn => by simp [a,hn])]
    exact Finset.sum_congr rfl fun n hn => by simp [a,hn]
  have h := mellin_prefix_energy a u (summable_of_ne_finset_zero (s := S) (fun n hn => by simp [a,hn]))
  unfold boundarySeries at h
  simpa only [causalKernel,oscillation,sum] using h

/-- Mellin–Parseval for finite linear combinations of translated cumulative
sums. Coefficients and logarithmic endpoints of the test kernel are arbitrary. -/
theorem translated_prefix_parseval (S K : Finset ℕ) (b c : ℕ → ℂ) (u v : ℕ → ℝ) :
    2*(∫ x : ℝ, ‖∑ n ∈ S, b n * ∑ j ∈ K,c j*causalKernel (u n+v j) x‖^2) =
      ∫ t : ℝ, ‖(∑ n ∈ S,b n*oscillation t (u n))*(∑ j ∈ K,c j*oscillation t (v j))‖^2*cauchyWeight t := by
  classical
  let D := (S ×ˢ K).image Nat.pairEquiv
  let a := fun l => b (Nat.pairEquiv.symm l).1*c (Nat.pairEquiv.symm l).2
  let w := fun l => u (Nat.pairEquiv.symm l).1+v (Nat.pairEquiv.symm l).2
  have expand (g : ℝ → ℂ) : (∑ l ∈ D,a l*g (w l)) = ∑ n ∈ S,b n*∑ j ∈ K,c j*g (u n+v j) := by
    dsimp [D]
    rw [Finset.sum_image (fun i _ j _ eq => Nat.pairEquiv.injective eq),Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [a,w,mul_assoc]
  have time (x : ℝ) := expand (fun k => causalKernel k x)
  have freq (t : ℝ) : (∑ l ∈ D,a l*oscillation t (w l))=(∑ n ∈ S,b n*oscillation t (u n))*(∑ j ∈ K,c j*oscillation t (v j)) := by
    rw [expand,Finset.sum_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold oscillation
    rw [show ((-(t*(u n+v j)):ℝ):ℂ)*I= ((-(t*u n):ℝ):ℂ)*I+((-(t*v j):ℝ):ℂ)*I by push_cast; ring,Complex.exp_add]; ring
  simpa only [time,freq] using finite_parseval D a w

end MR2016

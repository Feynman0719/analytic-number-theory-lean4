import MassRational
import ZPoly
import SplineTables
open Polynomial MeasureTheory Real Set Finset
noncomputable section
namespace SplineGap

def chebPair : ℕ → List ℤ × List ℤ
  | 0 => ([1],[0,1])
  | n+1 =>
    let (p,q) := chebPair n
    (q,zadd (0::zmulC 2 q) (zmulC (-1) p))
theorem chebSpec (n : ℕ) (x : ℝ) :
    zval (chebPair n).1 x = (Chebyshev.T ℝ n).eval x ∧
    zval (chebPair n).2 x = (Chebyshev.T ℝ ((n:ℤ)+1)).eval x := by
  induction n with
  | zero => simp [chebPair,zval]
  | succ n ih =>
    simp only [chebPair,Nat.cast_succ,ih.2,true_and,zaddSpec,zval,Int.cast_zero,zero_add,
      zmulCSpec,ih.1,Int.cast_ofNat,Int.cast_neg,Int.cast_one]
    rw [Chebyshev.T_add_one ℝ ((n:ℤ)+1)]
    simp
    ring

def zsum : List (List ℤ) → List ℤ := List.foldr zadd []
theorem zsumSpec (l : List (List ℤ)) (x : ℝ) : zval (zsum l) x = (l.map (fun p => zval p x)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => exact (zaddSpec a (zsum l) x).trans (by rw [ih]; rfl)
def cp (j : ℤ) := (chebPair j.natAbs).1
theorem cpSpec (j : ℤ) (x : ℝ) : zval (cp j) x = (Chebyshev.T ℝ j).eval x := by
  rw [cp,(chebSpec _ _).1,Int.natCast_natAbs]
  rcases le_total 0 j with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,Chebyshev.T_neg]

def pInt : List ℤ := zsum (terms.map (fun a => zmulC a.2 (cp a.1)))
theorem pIntSpec (x : ℝ) : zval pInt x = 10^15 * P.eval x := by
  unfold pInt P
  rw [zsumSpec]
  generalize terms = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons,eval_add,mul_add,ih,zmulCSpec,cpSpec,polyTerm,eval_mul,eval_C]
    ring

theorem knotValue (j : ℤ) : spline 13 (j:ℝ) = (fromTable tab13 (j+7) 0:ℝ) := by
  let f := fun v : ℝ => spline 13 ((j:ℝ)+7+v-7)
  let g := val 13 (cellCoeff 13 (j+7))
  have hf : Continuous f := (splineContinuous 12).comp ((continuous_const.add continuous_id).sub continuous_const)
  have hg : Continuous g := by unfold g val; fun_prop
  have h : EqOn f g (Ioo 0 1) := by
    intro v hv
    simpa only [f,g,Int.cast_add,Int.cast_ofNat,show ((13:ℕ)+1:ℝ)/2 = 7 by norm_num] using
      splineCell 13 (j+7) v hv.1 hv.2
  have hc := h.closure hf hg
  rw [closure_Ioo (by norm_num)] at hc
  have he := hc (show (0:ℝ) ∈ Set.Icc 0 1 by norm_num)
  simpa [f,g,val,Finset.sum_range_succ',tab13_spec _ _ (show 0 ≤ 13 by decide)] using he

def knotInt (j : ℤ) : ℤ := ⌊6227020800 * fromTable tab13 (j+7) 0⌋
theorem knotIntSpec (j : ℤ) (hj : j ∈ lattice) :
    (knotInt j:ℝ) = 6227020800 * spline 13 (j:ℝ) := by
  rw [knotValue]
  have he : ((knotInt j:ℤ):ℚ) = 6227020800 * fromTable tab13 (j+7) 0 := by
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hj
    interval_cases j <;> decide +kernel
  exact_mod_cast he

def kInt := zsum ((List.range 15).map (fun k : ℕ => zmulC (knotInt ((k:ℤ)-7)) (cp ((k:ℤ)-7))))
theorem kIntSpec (x : ℝ) : zval kInt x = 6227020800 * kernelPolynomial.eval x := by
  unfold kInt kernelPolynomial
  rw [zsumSpec,eval_finsetSum,Finset.mul_sum]
  simp only [List.map_map,Function.comp_def,zmulCSpec,cpSpec,eval_mul,eval_C]
  have h {j : ℤ} (hj : j ∈ lattice) :
      6227020800*(spline 13 (j:ℝ)*(Chebyshev.T ℝ j).eval x) =
      (knotInt j:ℝ)*(Chebyshev.T ℝ j).eval x := by rw [knotIntSpec j hj,mul_assoc]
  rw [Finset.sum_congr rfl (fun j hj => h hj)]
  have hl : lattice = ((List.range 15).map (fun k : ℕ => (k:ℤ)-7)).toFinset := by decide +kernel
  rw [hl,List.sum_toFinset]
  · simp [List.map_map,Function.comp_def]
  · apply List.Nodup.map _ List.nodup_range
    intro a b hab
    change (a:ℤ)-7=(b:ℤ)-7 at hab; omega
end SplineGap

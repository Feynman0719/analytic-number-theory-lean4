import TailSum
import SplineTables
import Reflect
open MeasureTheory Real Set Finset
noncomputable section
namespace SplineGap

def exactWeight (m : ℕ) (i : ℕ) : ℚ :=
  (terms.map (fun a => ((a.2:ℚ)/10^15) * fromTable tab13 ((m:ℤ)-a.1+7) i)).sum
theorem exactWeightSpec (m i : ℕ) (h : i≤13) : exactWeight m i = wCoeff m i := by
  simp only [exactWeight,wCoeff,tab13_spec _ i h]
def unitScale : ℚ := 6227020800 * 10^15
def coeffMatch (m : ℕ) (p : List ℤ) : Bool :=
  (List.range 14).all fun i => decide (((p[i]?.getD 0:ℤ):ℚ) = unitScale * exactWeight m i)
private theorem hornerFinite (p : List ℚ) (x : ℝ) :
    peval p x = ∑ i ∈ range p.length, ((p[i]?.getD 0:ℚ):ℝ) * x^i := by
  induction p with
  | nil => simp [peval]
  | cons a p ih =>
    simp only [List.length_cons,Finset.sum_range_succ',List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,peval,ih,pow_zero,mul_one,pow_succ,
      Finset.mul_sum]
    rw [add_comm a.cast]
    apply congrArg (· + _)
    apply Finset.sum_congr rfl
    intro i _
    ring
theorem checkedValue (m : ℕ) (p : List ℤ) (hlen : p.length=14)
    (hc : coeffMatch m p = true) (u : ℝ) :
    peval (p.map (fun i : ℤ => (i:ℚ))) u = (unitScale:ℝ)*val 13 (wCoeff m) u := by
  rw [hornerFinite,List.length_map,hlen]
  simp only [val,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ 13 := by have := mem_range.mp hi; omega
  have he := of_decide_eq_true (List.all_eq_true.mp hc i (List.mem_range.mpr (mem_range.mp hi)))
  rw [exactWeightSpec _ _ hi'] at he
  have hreal := congrArg (fun q : ℚ => (q:ℝ)) he
  have hlt : i < p.length := by omega
  simp only [List.getElem?_eq_getElem hlt,Option.getD_some,Rat.cast_mul,Rat.cast_intCast] at hreal
  rw [List.getElem?_map,List.getElem?_eq_getElem hlt]
  simp only [Option.map_some,Option.getD_some,Rat.cast_intCast]
  rw [hreal,mul_assoc]

theorem checkedCellBound (m : ℕ) (p : List ℤ) (h : ℚ) (d : ℕ) (hlen : p.length = 14)
    (hc : coeffMatch m p = true) (hv : certifyArea (p.map (fun i : ℤ => (i:ℚ))) d ≤ h) :
    tailCellMass m ≤ (h/unitScale:ℚ) := by
  have hs : (0:ℝ)<(unitScale:ℝ) := by norm_num [unitScale]
  have he : positiveArea (p.map (fun i : ℤ => (i:ℚ))) = (unitScale:ℝ)*tailCellMass m := by
    unfold positiveArea tailCellMass
    rw [←intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro u _
    dsimp only
    rw [checkedValue m p hlen hc, mul_max_of_nonneg _ _ hs.le,mul_zero]
  have bound := certifySound d (p.map (fun i : ℤ => (i:ℚ)))
  rw [he] at bound
  push_cast
  apply (le_div_iff₀ hs).2
  rw [mul_comm]
  exact bound.trans (by exact_mod_cast hv)
end SplineGap

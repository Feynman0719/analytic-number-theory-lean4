import LeftEdge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
noncomputable section
set_option autoImplicit false
open Complex MeasureTheory Set Salt.MR Ingham

namespace ShortPrimes
theorem weight_bound {x h : ℝ} {p : ℂ} (hx : 0<x) (hh : 0≤h)
    (hp : p≠0) (hr : p.re≤1) : ‖weight x (x+h) p‖ ≤ h*x^(p.re-1) := by
  have xy : x≤x+h := by linarith
  have cond : p-1≠ -1 ∧ (0:ℝ) ∉ uIcc x (x+h) := by
    refine ⟨fun e => hp (by linear_combination e),?_⟩
    rw [uIcc_of_le xy]; exact fun e => hx.not_ge e.1
  have eq := integral_cpow (Or.inr cond)
  rw [sub_add_cancel] at eq
  rw [weight,← eq]
  have pt (v : ℝ) (hv : v ∈ Ioc x (x+h)) :
      ‖(v:ℂ)^(p-1)‖≤x^(p.re-1) := by
    rw [norm_cpow_eq_rpow_re_of_pos (hx.trans hv.1)]
    exact Real.rpow_le_rpow_of_nonpos hx hv.1.le (by simpa using sub_nonpos.mpr hr)
  apply (intervalIntegral.norm_integral_le_of_norm_le xy (ae_of_all _ pt) (intervalIntegrable_const)).trans_eq
  simp [intervalIntegral.integral_const]

theorem zero_sum_bound {x h : ℝ} (hx : 0<x) (hh : 0≤h) (U : ℝ) :
    ‖zeroTerm x (x+h) U‖ ≤ h*∑ p ∈ (stripZeros_finite U).toFinset,
      (analyticOrderNatAt riemannZeta p : ℝ)*x^(p.re-1) := by
  unfold zeroTerm
  apply (norm_sum_le ..).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  obtain ⟨_,r,_,z⟩ := (stripZeros_finite U).mem_toFinset.mp hp
  have nz : p≠0 := by intro e; subst p; rw [riemannZeta_zero] at z; norm_num at z
  simp only [norm_mul,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_right (weight_bound hx hh nz r) (Nat.cast_nonneg _)).trans_eq
  ring

/-- Abel summation with the positive-height count of the sealed density theorem,
including multiplicities and zeros exactly on the lower boundary. -/
theorem density_partial_summation {x a : ℝ} (hx : 1<x) (ha : a≤1) (U : ℝ) :
    ∑ p ∈ (zeroRegion_finite a U).toFinset, (analyticOrderNatAt riemannZeta p : ℝ)*x^p.re =
      (zeroCount a U:ℝ)*x^a +
        Real.log x * ∫ v in a..1, (zeroCount v U:ℝ)*x^v := by
  classical
  let Z := (zeroRegion_finite a U).toFinset
  let m := fun p : ℂ => (analyticOrderNatAt riemannZeta p:ℝ)
  let f := fun p : ℂ => (Iic p.re).indicator (fun v : ℝ => m p*x^v)
  have xp : 0<x := by linarith
  have lp := Real.log_pos hx
  have intg (p : ℂ) : IntervalIntegrable (f p) volume a 1 := by
    have cont : Continuous (fun v : ℝ => m p*x^v) := by simp_rw [Real.rpow_def_of_pos xp]; fun_prop
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha]
    exact ((cont.intervalIntegrable ..).1).indicator measurableSet_Iic
  have onePt (p : ℂ) (hp : p∈Z) :
      m p*x^p.re = m p*x^a + Real.log x * ∫ v in a..1, f p v := by
    obtain ⟨hz,lo,_,_⟩ := (zeroRegion_finite a U).mem_toFinset.mp hp
    have hi : p.re≤1 := le_of_not_ge (fun h => riemannZeta_ne_zero_of_one_le_re h hz)
    change _ = _ + _ * ∫ v in a..1, ({r : ℝ | r≤p.re}).indicator (fun t => m p*x^t) v
    rw [intervalIntegral.integral_indicator (show p.re∈Icc a 1 from ⟨lo,hi⟩),
      intervalIntegral.integral_const_mul,integral_rpow_base xp lp.ne']
    field_simp; ring
  have count (v : ℝ) (hv : a≤v) :
      (zeroRegion_finite v U).toFinset = Z.filter (fun p => v≤p.re) := by
    ext p
    simp only [Finset.mem_filter,Set.Finite.mem_toFinset,Z,zeroRegion,Set.mem_ofPred_eq]
    exact ⟨fun ⟨z,r,l,u⟩ => ⟨⟨z,hv.trans r,l,u⟩,r⟩, fun ⟨⟨z,_,l,u⟩,r⟩ => ⟨z,r,l,u⟩⟩
  have sumPt (v : ℝ) (hv : v ∈ uIcc a 1) :
      (∑ p ∈ Z, f p v)=(zeroCount v U:ℝ)*x^v := by
    rw [uIcc_of_le ha] at hv
    simp only [zeroCount,Nat.cast_sum,count v hv.1,Finset.sum_mul,Finset.sum_filter]
    apply Finset.sum_congr rfl; intro p _
    simp [f,m,Set.indicator_apply]
  change ∑ p ∈ Z, m p*x^p.re = _
  rw [Finset.sum_congr rfl onePt,Finset.sum_add_distrib,← Finset.mul_sum,
    ← intervalIntegral.integral_finsetSum (fun p _ => intg p),intervalIntegral.integral_congr sumPt,
    ← Finset.sum_mul]
  simp [zeroCount,m,Z]
end ShortPrimes

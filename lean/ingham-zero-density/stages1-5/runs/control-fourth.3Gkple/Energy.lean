import Arithmetic
noncomputable section
set_option autoImplicit false
open Complex Finset MeasureTheory Filter Ingham
open scoped Topology
namespace Fourth
def budget (N : ℕ) : ℝ := Real.exp 1*(2+Real.log N)^4
private def tilt (N : ℕ) : ℝ := 1+1/(1+Real.log N)
private theorem tilt_bounds {N : ℕ} (hN : 1≤N) :
    1<tilt N ∧ tilt N≤2 ∧ (N:ℝ)^(tilt N-1) ≤ Real.exp 1 := by
  have h : 0≤Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have hp : 0<1+Real.log N := by positivity
  have hx : 0<(N:ℝ) := by exact_mod_cast hN
  unfold tilt
  refine ⟨by linarith [one_div_pos.mpr hp],by linarith [(one_div_le_one_div_of_le zero_lt_one (show 1≤1+Real.log N by linarith))],?_⟩
  rw [Real.rpow_def_of_pos hx,add_sub_cancel_left,Real.exp_le_exp]
  rw [mul_one_div, div_le_one hp]; linarith
private theorem mass_tilt {N : ℕ} (hN : 1≤N) (S : Finset ℕ) :
    (∑ n ∈ S,(tau n)^2*(n:ℝ)^(-tilt N)) ≤ (2+Real.log N)^4 := by
  apply (mass (tilt_bounds hN).1 S).trans_eq
  simp [tilt]; ring

theorem head_mass {N : ℕ} (hN : 1≤N) :
    (∑ n ∈ Icc 1 N,(tau n)^2*(n:ℝ)⁻¹) ≤ budget N := by
  obtain ⟨hu,_,he⟩ := tilt_bounds hN
  calc
    _ ≤ ∑ n ∈ Icc 1 N, Real.exp 1*((tau n)^2*(n:ℝ)^(-tilt N)) := by
      apply sum_le_sum; intro n hn
      have pos : 0<(n:ℝ) := by exact_mod_cast (mem_Icc.mp hn).1
      have h := (Real.rpow_le_rpow pos.le (show (n:ℝ)≤N by exact_mod_cast (mem_Icc.mp hn).2) (sub_nonneg.mpr hu.le)).trans he
      rw [← Real.rpow_neg_one,show (-1:ℝ) = (tilt N-1)+(-tilt N) by ring,Real.rpow_add pos]
      calc
        _ ≤ (tau n)^2*(Real.exp 1*(n:ℝ)^(-tilt N)) := by gcongr
        _ = _ := by ring
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (mass_tilt hN _) (Real.exp_pos _).le

theorem tail_mass {N : ℕ} (hN : 1≤N) (S : Finset ℕ) :
    (∑ n ∈ S.filter (N<·), (N:ℝ)*(tau n)^2*(n:ℝ)^(-2:ℝ)) ≤ budget N := by
  obtain ⟨_,hu,he⟩ := tilt_bounds hN
  have pos : 0<(N:ℝ) := by exact_mod_cast hN
  calc
    _ ≤ ∑ n ∈ S.filter (N<·), Real.exp 1*((tau n)^2*(n:ℝ)^(-tilt N)) := by
      apply sum_le_sum; intro n h
      have hn : (N:ℝ)≤n := by exact_mod_cast (mem_filter.mp h).2.le
      have p := pos.trans_le hn
      have mono := Real.rpow_le_rpow_of_nonpos pos hn (sub_nonpos.mpr hu)
      have fac : (N:ℝ)*(n:ℝ)^(tilt N-2) ≤ Real.exp 1 := by
        apply (mul_le_mul_of_nonneg_left mono pos.le).trans
        simpa only [← Real.rpow_add_one pos.ne',show tilt N-2+1=tilt N-1 by ring,mul_comm (N:ℝ)] using he
      rw [show (-2:ℝ) = (tilt N-2)+(-tilt N) by ring,Real.rpow_add p]
      calc
        _ = ((N:ℝ)*(n:ℝ)^(tilt N-2))*((tau n)^2*(n:ℝ)^(-tilt N)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right fac (by positivity)
    _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (mass_tilt hN _) (Real.exp_pos _).le

#print axioms tilt
#print axioms tilt_bounds
#print axioms mass_tilt
end Fourth

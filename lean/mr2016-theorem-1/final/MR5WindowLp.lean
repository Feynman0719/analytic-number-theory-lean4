import MR5Sampling
import MR5RelativeMain
import Mathlib.MeasureTheory.Function.L2Space

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Filter Finset
namespace MR2016

lemma logWindow_memLp (S : Finset ℕ) (a : ℕ → ℂ) (r : ℝ) (rp : 0<r) :
    MemLp (logWindow S a r) 2 volume := by
  let c := fun x : ℝ => ((Real.exp (-x)/(Real.exp r-1):ℝ):ℂ)
  let I := fun n : ℕ => Set.Ioc (Real.log n-r) (Real.log n)
  let f := fun n : ℕ => (I n).indicator (fun x => c x*a n)
  have den := sub_pos.mpr (Real.one_lt_exp_iff.mpr rp)
  have eq (x : ℝ) : logWindow S a r x=∑ n ∈ S,f n x := by
    dsimp only [logWindow]; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro n _
    simp only [f,c,I,Set.indicator,Set.mem_Ioc]
    by_cases b : x≤Real.log n ∧ Real.log n<x+r
    · rw [ite_eq_left b,ite_eq_left (show Real.log n-r<x ∧ x≤Real.log n from ⟨by linarith [b.2],b.1⟩)]
    · rw [ite_eq_right b,ite_eq_right (show ¬(Real.log n-r<x ∧ x≤Real.log n) from fun h => b ⟨h.2,by linarith [h.1]⟩),mul_zero]
  simp_rw [funext eq]
  apply memLp_finsetSum S
  intro n _
  let A := Real.exp (-(Real.log n-r))/(Real.exp r-1)*‖a n‖
  have maj : MemLp ((I n).indicator (fun _ => A)) 2 volume :=
    memLp_indicator_const _ measurableSet_Ioc.nullMeasurableSet _ (.inr measure_Ioc_lt_top.ne)
  have meas : AEStronglyMeasurable (f n) volume := by
    apply Measurable.aestronglyMeasurable
    exact (show Continuous (fun x => c x*a n) by dsimp [c]; fun_prop).measurable.indicator measurableSet_Ioc
  apply maj.mono' meas (.of_forall fun x => ?_)
  by_cases inI : x∈I n
  · simp only [f,Set.indicator_of_mem inI,norm_mul,c,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (Real.exp_pos _).le den.le)]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg inI.1.le)) den.le) (norm_nonneg _)
  · simp [f,Set.indicator_of_notMem inI]

lemma log_window_gap_integrable (S : Finset ℕ) (a : ℕ → ℂ) {r R : ℝ} (rp : 0<r) (RP : 0<R) :
    let d := fun z => ‖logWindow S a r z-logWindow S a R z‖
    (∀ x y : ℝ,IntervalIntegrable d volume x y) ∧ Integrable (fun z => d z^2) := by
  let v := (logWindow_memLp S a r rp).sub (logWindow_memLp S a R RP)
  refine ⟨?_,(memLp_two_iff_integrable_sq_norm v.aestronglyMeasurable).mp v⟩
  intro x y
  rw [intervalIntegrable_iff]
  let : IsFiniteMeasure (volume.restrict (Set.uIoc x y)) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  exact (v.norm.restrict (s := Set.uIoc x y)).integrable (by norm_num)

end MR2016

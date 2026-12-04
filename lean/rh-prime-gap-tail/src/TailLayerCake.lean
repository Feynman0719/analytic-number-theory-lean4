import TailTransfer
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
open MeasureTheory Set Real intervalIntegral
noncomputable section
namespace PrimeTail

def blockMoment (x : ℝ) := ∑ n ∈ indices x 0, (gap n)^2

theorem indices_filter (x N : ℝ) : indices x N = (indices x 0).filter (fun n => N ≤ gap n) := by
  ext n
  simp [mem_indices,gap_nonneg,and_assoc]

theorem tail_integrable (x a b : ℝ) : IntervalIntegrable (tail x) volume a b := by
  have he : tail x = fun N => ∑ n ∈ indices x 0,
      (Iic (gap n)).indicator (fun _ => gap n) N := by
    funext N
    rw [tail,indices_filter,Finset.sum_filter]
    simp [indicator,mem_Iic]
  rw [he]
  rw [intervalIntegrable_iff]
  apply integrable_finsetSum
  intro n hn
  apply IntegrableOn.indicator _ measurableSet_Iic
  exact integrableOn_const (hs := measure_Ioc_lt_top.ne)

theorem layer_cake {x D : ℝ} (hD : 0≤D) (hgap : ∀ n ∈ indices x 0, gap n ≤ D) :
    blockMoment x = ∫ t in 0..D, tail x t := by
  rw [integral_of_le hD]
  have he : tail x = fun t => ∑ n ∈ indices x 0,
      (Iic (gap n)).indicator (fun _ => gap n) t := by
    funext t; rw [tail,indices_filter,Finset.sum_filter]; simp [indicator,mem_Iic]
  rw [he,MeasureTheory.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro n hn
    rw [MeasureTheory.integral_indicator measurableSet_Iic,Measure.restrict_restrict measurableSet_Iic]
    have e : Iic (gap n) ∩ Ioc (0:ℝ) D = Ioc 0 (gap n) := by
      ext u
      simp only [mem_inter_iff,mem_Iic,mem_Ioc]
      constructor
      · rintro ⟨a,b,_⟩; exact ⟨b,a⟩
      · rintro ⟨a,b⟩; exact ⟨b,a,b.trans (hgap _ hn)⟩
    rw [e,setIntegral_const,volume_real_Ioc_of_le (gap_nonneg _),smul_eq_mul]
    ring
  · intro n _
    apply IntegrableOn.indicator _ measurableSet_Iic
    exact integrableOn_const (hs := measure_Ioc_lt_top.ne)

theorem log_kernel_primitive (a b c : ℝ) (ha : 0<a) (hab : a≤b) (hc : 0<c) :
    (∫ t in a..b, (log (c/t))^2/t) = ((log (c/a))^3-(log (c/b))^3)/3 := by
  have H (t : ℝ) (ht : t∈uIcc a b) : 0<t := ha.trans_le ((uIcc_of_le hab) ▸ ht).1
  have HD (t : ℝ) (ht : t∈uIcc a b) : HasDerivAt (fun u => -(log c-log u)^3/3)
      ((log (c/t))^2/t) t := by
    have h := ((((Real.hasDerivAt_log (H t ht).ne').const_sub (log c)).pow 3).neg).div_const 3
    convert h using 1
    rw [log_div hc.ne' (H t ht).ne']
    ring
  have hi : IntervalIntegrable (fun t => (log (c/t))^2/t) volume a b := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    have h := H t ht
    fun_prop (disch := positivity)
  have he := integral_eq_sub_of_hasDerivAt HD hi
  rw [he,log_div hc.ne' ha.ne',log_div hc.ne' (ha.trans_le hab).ne']
  ring
end PrimeTail

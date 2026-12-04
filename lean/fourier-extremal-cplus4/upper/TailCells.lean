import Cells
import Support
open MeasureTheory Real Set Finset
noncomputable section
namespace SplineGap
def wCoeff (m : ℤ) (i : ℕ) : ℚ :=
  (terms.map (fun a => ((a.2:ℚ)/10^15) * cellCoeff 13 (m-a.1+7) i)).sum
theorem witnessCell (m : ℤ) {u : ℝ} (h₀ : 0 < u) (h₁ : u < 1) :
    W (((m:ℝ)+u)/28) = val 13 (wCoeff m) u := by
  unfold W wCoeff
  generalize terms = l
  induction l with
  | nil => simp [val]
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons, val,Rat.cast_add,add_mul,Finset.sum_add_distrib] at ih ⊢
    rw [ih,add_left_inj]
    simp only [weight,shift,Rat.cast_mul,Rat.cast_div,Rat.cast_intCast,Rat.cast_pow,Rat.cast_ofNat,
      mul_assoc,← Finset.mul_sum]
    congr 1
    have h := splineCell 13 (m-a.1+7) u h₀ h₁
    rw [show 28*(((m:ℝ)+u)/28)-(a.1:ℝ) = ((m-a.1+7:ℤ):ℝ)+u-((13:ℕ)+1:ℝ)/2 by push_cast; ring]
    exact h

def rightPart (t : ℝ) := max (W t) 0
theorem rightPartContinuous : Continuous rightPart := W_continuous.max continuous_const
theorem tailWindow : T = 2 * ∫ t in (1:ℝ)..163/28, rightPart t := by
  let R : ℝ := 163/28
  let f := fun t : ℝ => ({t : ℝ | 1 < |t|} : Set ℝ).indicator rightPart t
  have he (t : ℝ) : f t = (Icc (-R) (-1)).indicator rightPart t +
      (Icc 1 R).indicator rightPart t ∨ t = 1 ∨ t = -1 := by
    by_cases h₁ : t = 1
    · exact Or.inr (Or.inl h₁)
    by_cases h₂ : t = -1
    · exact Or.inr (Or.inr h₂)
    left
    by_cases hs : t ∈ Icc (-R) R
    · have split : (1 < |t|) ↔ t < -1 ∨ 1 < t := by rw [lt_abs]; constructor <;> rintro (h|h) <;> first | left; linarith | right; linarith
      by_cases ht : 1 < |t|
      · obtain ha|ha := split.mp ht
        · have hl : t ∈ Icc (-R) (-1) := ⟨hs.1,ha.le⟩
          have hr : t ∉ Icc 1 R := fun h => by linarith [h.1]
          simp [f,Set.indicator,ht,hl,hr]
        · have hr : t ∈ Icc 1 R := ⟨ha.le,hs.2⟩
          have hl : t ∉ Icc (-R) (-1) := fun h => by linarith [h.2]
          simp [f,Set.indicator,ht,hl,hr]
      · have hl : t ∉ Icc (-R) (-1) := fun h => ht (split.mpr (Or.inl (lt_of_le_of_ne h.2 h₂)))
        have hr : t ∉ Icc 1 R := fun h => ht (split.mpr (Or.inr (lt_of_le_of_ne h.1 (Ne.symm h₁))))
        simp [f,Set.indicator,ht,hl,hr]
    · have hz : W t = 0 := Function.notMem_support.mp (fun hh => hs (W_support hh))
      have hr : rightPart t = 0 := by simp [rightPart,hz]
      simp [f,Set.indicator,hr]
  have ae : f =ᵐ[volume] fun t => (Icc (-R) (-1)).indicator rightPart t +
      (Icc 1 R).indicator rightPart t := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (1:ℝ)),compl_mem_ae_iff.mpr (measure_singleton (μ := volume) (-1:ℝ))] with t ht ht'
    exact (he t).resolve_right (not_or.mpr ⟨ht,ht'⟩)
  have hInt : Integrable rightPart := W_integrable.pos_part
  have hT : T = ∫ t, f t := (integral_indicator (isOpen_lt continuous_const continuous_abs).measurableSet).symm
  rw [hT,integral_congr_ae ae,integral_add (hInt.indicator measurableSet_Icc) (hInt.indicator measurableSet_Icc)]
  simp only [integral_indicator measurableSet_Icc,integral_Icc_eq_integral_Ioc]
  rw [←intervalIntegral.integral_of_le (show -R ≤ -1 by norm_num [R]),
    ←intervalIntegral.integral_of_le (show 1 ≤ R by norm_num [R])]
  have hneg : (∫ x in (1:ℝ)..R, rightPart x) = ∫ x in -R..-1, rightPart x := by
    simpa only [rightPart,W_even] using intervalIntegral.integral_comp_neg (a := (1:ℝ)) (b := R) rightPart
  rw [←hneg]
  ring
end SplineGap

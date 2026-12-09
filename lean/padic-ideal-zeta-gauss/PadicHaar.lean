import PadicIdealZeta
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Group.Measure

/-! Normalized additive Haar measures on the integers and field, and exact integration of functions of a residue. -/

open MeasureTheory Set TopologicalSpace
open scoped ENNReal
namespace PadicMass
noncomputable section
variable (p : ℕ) [Fact p.Prime]
scoped instance : MeasurableSpace ℤ_[p] := borel _
scoped instance : BorelSpace ℤ_[p] := ⟨rfl⟩
scoped instance : MeasurableSpace ℚ_[p] := borel _
scoped instance : BorelSpace ℚ_[p] := ⟨rfl⟩
def intHaar : Measure ℤ_[p] := Measure.addHaarMeasure
  (⟨⟨univ,isCompact_univ⟩,by simp⟩ : PositiveCompacts ℤ_[p])
instance : (intHaar p).IsAddHaarMeasure := by unfold intHaar; infer_instance
instance : IsProbabilityMeasure (intHaar p) :=
  ⟨Measure.addHaarMeasure_self⟩
def unitBall : PositiveCompacts ℚ_[p] :=
  ⟨⟨Metric.closedBall 0 1,isCompact_closedBall _ _⟩,
    ⟨0,mem_interior_iff_mem_nhds.mpr (Metric.closedBall_mem_nhds _ zero_lt_one)⟩⟩
def fieldHaar : Measure ℚ_[p] := Measure.addHaarMeasure (unitBall p)
instance : (fieldHaar p).IsAddHaarMeasure := by unfold fieldHaar; infer_instance
theorem fieldHaar_unit : fieldHaar p (Metric.closedBall 0 1) = 1 :=
  Measure.addHaarMeasure_self

theorem fiber_set (k : ℕ) (y : ℤ_[p]) :
    (modPow p k) ⁻¹' {modPow p k y} = {x | ‖x-y‖ ≤ (p : ℝ)^(-(k : ℤ))} := by
  ext x
  change modPow p k x = modPow p k y ↔ _
  rw [← sub_eq_zero,← map_sub,← RingHom.mem_ker,PadicInt.ker_toZModPow]
  exact ((x-y).norm_le_pow_iff_mem_span_pow k).symm

theorem measurable_modPow (k : ℕ) : Measurable (modPow p k) := by
  apply measurable_to_countable
  intro y
  rw [fiber_set]
  exact measurableSet_le (by fun_prop) measurable_const

theorem fiber_mass (k : ℕ) (a : ZMod (p^k)) :
    intHaar p ((modPow p k) ⁻¹' {a}) = (p^k : ℝ≥0∞)⁻¹ := by
  let m := intHaar p
  let f := modPow p k
  have same (z : ZMod (p^k)) : m (f ⁻¹' {z}) = m (f ⁻¹' {0}) := by
    obtain ⟨y,hy⟩ := onto p k z
    have e : f ⁻¹' {z} = (fun x ↦ x + (-y)) ⁻¹' (f ⁻¹' {0}) := by
      ext x
      change f x = z ↔ f (x + -y) = 0
      simp [f,← hy,← sub_eq_add_neg,sub_eq_zero]
    rw [e,measure_preimage_add_right]
  have total : (∑ z : ZMod (p^k), m (f ⁻¹' {z})) = 1 := by
    rw [← tsum_fintype (L := .unconditional _),← measure_iUnion]
    · have hu : (⋃ i : ZMod (p^k), ({i} : Set _)) = univ := by ext; simp
      simp [← preimage_iUnion,hu,m]
    · exact fun i j hij ↦ (Set.disjoint_singleton.mpr hij).preimage f
    · exact fun i ↦ measurable_modPow p k (measurableSet_singleton i)
  simp_rw [same] at total
  simp [nsmul_eq_mul] at total
  change m (f ⁻¹' {a}) = _
  rw [same,← one_div]
  apply (ENNReal.eq_div_iff (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) (by finiteness)).2
  simpa [mul_comm] using total

theorem intHaar_ideal (k : ℕ) : intHaar p ((layerIdeal p k).val : Set ℤ_[p]) =
    (p^k : ℝ≥0∞)⁻¹ := fiber_mass p k 0

theorem haar_average (k : ℕ) (g : ZMod (p^k) → ℂ) :
    (∫ x, g (modPow p k x) ∂intHaar p) =
      (p^k : ℂ)⁻¹ * ∑ a, g a := by
  rw [← integral_map (measurable_modPow p k).aemeasurable
    (by exact (measurable_of_countable g).aestronglyMeasurable)]
  rw [integral_fintype]
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    simp [measureReal_def,Measure.map_apply (measurable_modPow p k),fiber_mass,
      Complex.real_smul]
  · exact .of_finite
end
end PadicMass

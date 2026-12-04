module

public import Mathlib.Analysis.Fourier.PoissonSummation
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/- A finite positive cell measure may have atoms at grid boundaries. Integration
against the pushed-forward cell on the normalized torus treats those atoms
in the same way as the absolutely continuous part. -/
namespace W10DualPeriodization
open Filter MeasureTheory FourierTransform
open scoped SchwartzMap Topology

theorem samples_summable (f : 𝓢(ℝ, ℂ)) :
    Summable (fun n : ℤ => ‖f (n:ℝ)‖) := by
  apply Summable.norm
  exact summable_of_isBigO (Real.summable_abs_int_rpow one_lt_two)
    ((f.isBigO_cocompact_rpow (-2)).comp_tendsto Int.tendsto_coe_cofinite)

private theorem char_norm (n : ℤ) (x : ℝ) :
    ‖_root_.fourier n (x : UnitAddCircle)‖ = 1 := by
  change ‖(AddCircle.toCircle (n • (x : UnitAddCircle)) : ℂ)‖ = 1
  exact (AddCircle.toCircle (n • (x : UnitAddCircle))).norm_coe

/-- Pair the periodization of a Schwartz test with any finite positive cell.
The Fourier test on the right has a positive-phase character. Real even
spectral tests can subsequently use inversion to obtain samples of h. -/
theorem integrate_periodization (f : 𝓢(ℝ, ℂ)) (cell : Measure ℝ) [IsFiniteMeasure cell] :
    (∫ x : ℝ, (∑' n : ℤ, f (x + n)) ∂cell) =
      ∑' n : ℤ, (𝓕 f) (n:ℝ) *
        ∫ x : ℝ, _root_.fourier n (x : UnitAddCircle) ∂cell := by
  let term : ℤ → ℝ → ℂ := fun n x => (𝓕 f) n * _root_.fourier n (x : UnitAddCircle)
  have norm_term (n : ℤ) (x : ℝ) : ‖term n x‖ = ‖(𝓕 f) n‖ := by
    simp only [term, norm_mul, char_norm, mul_one]
  have term_int (n : ℤ) : Integrable (term n) cell := by
    apply (integrable_const (μ:=cell) (‖(𝓕 f) n‖)).mono'
    · have h : Continuous (term n) := by
        apply continuous_const.mul
        exact (_root_.fourier n).continuous.comp continuous_quotient_mk'
      exact h.aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun x => (norm_term n x).le)
  have norm_int : Summable (fun n : ℤ => ∫ x : ℝ, ‖term n x‖ ∂cell) := by
    simpa only [norm_term, integral_const, smul_eq_mul] using
      (samples_summable (𝓕 f)).mul_left (cell.real Set.univ)
  calc
    _ = ∫ x : ℝ, (∑' n : ℤ, term n x) ∂cell :=
      integral_congr_ae (Filter.Eventually.of_forall (fun x => f.tsum_eq_tsum_fourier x))
    _ = ∑' n : ℤ, ∫ x : ℝ, term n x ∂cell :=
      (integral_tsum_of_summable_integral_norm term_int norm_int).symm
    _ = _ := by
      apply tsum_congr
      intro n
      exact integral_const_mul _ _

end W10DualPeriodization

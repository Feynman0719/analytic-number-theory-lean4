import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic
open ProbabilityTheory MeasureTheory Filter Set Complex
open scoped Topology ENNReal
namespace OneSided
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

theorem integrableExp_of_taylor {x t R : ℝ} {F : ℂ → ℂ}
    (hX : Measurable X) (hn : ∀ᵐ ω ∂μ, 0 ≤ X ω)
    (hx : x ∈ interior (integrableExpSet X μ)) (ht : 0 ≤ t) (hR : t < R)
    (hF : DifferentiableOn ℂ F (Metric.ball (x:ℂ) R))
    (hEq : F =ᶠ[𝓝 (x:ℂ)] complexMGF X μ) : x+t ∈ integrableExpSet X μ := by
  let g (n : ℕ) (ω : Ω) := (t^n / n.factorial) * (X ω ^ n * Real.exp (x*X ω))
  have hg n : Integrable (g n) μ := (integrable_pow_mul_exp_of_mem_interior_integrableExpSet hx n).const_mul _
  have hgn n : 0 ≤ᵐ[μ] g n := hn.mono fun ω hω ↦ by dsimp [g]; positivity
  have hd n : iteratedDeriv n F x = (↑(∫ ω, X ω^n * Real.exp (x*X ω) ∂μ):ℂ) := by
    rw [hEq.iteratedDeriv_eq n,iteratedDeriv_complexMGF (by exact hx)]
    simp only [← integral_complex_ofReal,ofReal_mul,ofReal_pow,ofReal_exp]
  have hm : (x:ℂ)+(t:ℂ) ∈ Metric.ball (x:ℂ) R := by
    simpa [Metric.mem_ball,dist_eq_norm,abs_of_nonneg ht] using hR
  have sum := (Complex.hasSum_taylorSeries_on_ball hF hm).summable
  have cv (n : ℕ) : ((n.factorial:ℂ)⁻¹ • ((x:ℂ)+t-x)^n • iteratedDeriv n F x) =
      ((∫ ω, g n ω ∂μ : ℝ):ℂ) := by
    rw [hd,integral_const_mul]; push_cast; simp only [smul_eq_mul]; ring
  simp_rw [cv] at sum
  have hs := Complex.summable_ofReal.mp sum
  have hω (ω : Ω) : HasSum (fun n ↦ g n ω) (Real.exp ((x+t)*X ω)) := by
    have H := (NormedSpace.expSeries_div_hasSum_exp (t*X ω)).mul_right (Real.exp (x*X ω))
    simp only [← Real.exp_eq_exp_ℝ,← Real.exp_add] at H
    convert H using 1
    · ext n; dsimp [g]; rw [mul_pow]; ring
    · congr 1; ring
  refine ⟨(Real.measurable_exp.comp (measurable_const.mul hX)).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)]
  have he : (fun ω ↦ ENNReal.ofReal (Real.exp ((x+t)*X ω))) =ᵐ[μ]
      fun ω ↦ ∑' n, ENNReal.ofReal (g n ω) := by
    filter_upwards [ae_all_iff.mpr hgn] with ω h
    rw [← ENNReal.ofReal_tsum_of_nonneg h (hω ω).summable,(hω ω).tsum_eq]
  rw [lintegral_congr_ae he,lintegral_tsum (fun n ↦ (hg n).aemeasurable.ennreal_ofReal)]
  simp_rw [← ofReal_integral_eq_lintegral_ofReal (hg _) (hgn _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg_of_ae (hgn n)) hs]
  exact ENNReal.ofReal_lt_top
end OneSided

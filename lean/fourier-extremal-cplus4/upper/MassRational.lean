import Density
import Cells
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
open Real Set MeasureTheory Polynomial
noncomputable section
namespace SplineGap
def kernelPolynomial : ℝ[X] := ∑ j ∈ lattice, Polynomial.C (spline 13 (j:ℝ)) * Chebyshev.T ℝ j
def massPolynomial : ℝ[X] := P * kernelPolynomial
theorem densityPolynomial (θ : ℝ) : D θ = kernelPolynomial.eval (cos θ) := by
  rw [densityFinite]
  simp [kernelPolynomial,eval_finsetSum,Chebyshev.T_real_cos]
theorem profilePolynomial (θ : ℝ) : profile θ = |massPolynomial.eval (cos θ)| := by
  rw [profile,massPolynomial,eval_mul,abs_mul,←densityPolynomial,abs_of_nonneg (D_nonnegative θ)]

def rationalNode (x : ℝ) := (1-x^2)/(1+x^2)
private theorem nodeCos (x : ℝ) : cos (2*arctan x) = rationalNode x := by
  rw [cos_two_mul,cos_sq_arctan]
  unfold rationalNode
  field_simp
  ring

private theorem halfSubst (g : ℝ → ℝ) (hg : Continuous g) :
    ∫ θ in (0:ℝ)..π/2, g (cos θ) =
      ∫ x in (0:ℝ)..1, g (rationalNode x) * (2/(1+x^2)) := by
  let h := fun x : ℝ => 2*arctan x
  have hd (x : ℝ) : HasDerivAt h (2/(1+x^2)) x := by
    simpa only [h,mul_one_div] using (hasDerivAt_arctan x).const_mul 2
  have he := intervalIntegral.integral_comp_mul_deriv (a := (0:ℝ)) (b := 1)
    (g := fun θ => g (cos θ)) (fun x _ => hd x) (by fun_prop (disch := intros; positivity)) (hg.comp continuous_cos)
  simpa [h,Function.comp_def,arctan_one,nodeCos, show 2*(π/4)=π/2 by ring] using he.symm

theorem massRationalIntegral : M = (1/π) *
    ∫ x in (0:ℝ)..1,
      (|massPolynomial.eval (rationalNode x)| + |massPolynomial.eval (-rationalNode x)|) *
        (2/(1+x^2)) := by
  let g := fun z : ℝ => |massPolynomial.eval z|
  have hc : Continuous g := massPolynomial.continuous.abs
  have hf : Continuous (fun θ => g (cos θ)) := hc.comp continuous_cos
  have hneg : Continuous (fun z => g (-z)) := hc.comp continuous_neg
  rw [periodization]
  apply congrArg ((1/π)*·)
  simp_rw [profilePolynomial]
  change (∫ θ in (0:ℝ)..π, g (cos θ)) = _
  rw [←intervalIntegral.integral_add_adjacent_intervals (b := π/2)
    (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  have h₂ : (∫ θ in (π/2)..π, g (cos θ)) = ∫ θ in (0:ℝ)..π/2, g (-cos θ) := by
    have e := intervalIntegral.integral_comp_sub_left (a := (0:ℝ)) (b := π/2) (fun θ => g (cos θ)) π
    simpa only [cos_pi_sub,sub_zero,show π-π/2=π/2 by ring] using e.symm
  rw [h₂,halfSubst g hc,halfSubst (fun z => g (-z)) hneg]
  have hd : Continuous (fun x : ℝ => 2/(1+x^2)) := by fun_prop (disch := intros; positivity)
  have hn : Continuous rationalNode := by unfold rationalNode; fun_prop (disch := intros; positivity)
  rw [←intervalIntegral.integral_add (f := fun x => g (rationalNode x) * (2/(1+x^2)))
    (g := fun x => g (-rationalNode x) * (2/(1+x^2))) (((hc.comp hn).mul hd).intervalIntegrable _ _)
    (((hneg.comp hn).mul hd).intervalIntegrable _ _)]
  apply intervalIntegral.integral_congr
  intro x _
  exact (add_mul _ _ _).symm
end SplineGap

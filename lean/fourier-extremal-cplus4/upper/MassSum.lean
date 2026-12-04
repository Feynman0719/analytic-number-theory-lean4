import MassPatch
open Real MeasureTheory Set Finset
noncomputable section
namespace SplineGap

theorem patchSum (b : Bool) : (∫ x in (0:ℝ)..1, |fraction b x|) =
    (1/48) * ∑ j ∈ range 48, patchMass j b := by
  let f := fun t : ℝ => |fraction b (t/48)|
  have hc : Continuous f := ((fractionContinuous b).comp (continuous_id.div_const _)).abs
  have hs (n : ℕ) : ∫ t in (0:ℝ)..n, f t = ∑ j ∈ range n, patchMass j b := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hnext : (∫ t in (n:ℝ)..n+1, f t) = patchMass n b := by
        have e := intervalIntegral.integral_comp_add_right (a := (0:ℝ)) (b := 1) f (n:ℝ)
        rw [zero_add,add_comm 1] at e
        rw [←e]
        apply intervalIntegral.integral_congr
        intro x _
        dsimp [f,patchMass]
        rw [add_comm x]
      rw [Finset.sum_range_succ,←ih,←hnext,intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)]
      norm_num
  rw [←hs]
  change _ = (1/48) * ∫ t in (0:ℝ)..(48:ℝ), (fun x => |fraction b x|) (t/48)
  rw [intervalIntegral.integral_comp_div (fun x => |fraction b x|) (by norm_num : (48:ℝ)≠0)]
  norm_num
  ring
theorem massPatchSum : M * π * 48 =
    ∑ j ∈ range 48, (patchMass j false + patchMass j true) := by
  have e : M = (1/π) * ((∫ x in (0:ℝ)..1, |fraction false x|) +
      ∫ x in (0:ℝ)..1, |fraction true x|) := by
    rw [massRationalIntegral,←intervalIntegral.integral_add
      ((fractionContinuous false).abs.intervalIntegrable _ _) ((fractionContinuous true).abs.intervalIntegrable _ _)]
    apply congrArg ((1/π)*·)
    apply intervalIntegral.integral_congr
    intro x _
    change _ = |massPolynomial.eval (rationalNode x) * (2/(1+x^2))| + |massPolynomial.eval (-rationalNode x)*(2/(1+x^2))|
    dsimp only
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0<2/(1+x^2)),add_mul]
  rw [e,patchSum,patchSum,Finset.sum_add_distrib]
  field_simp
end SplineGap

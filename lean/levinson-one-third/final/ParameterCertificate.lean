import DifferentiateMoment

noncomputable section
open MeasureTheory
namespace Levinson.Young

theorem integral_affine_sq (a b : ℝ) :
    (∫ u : ℝ in 0..1, (a+b*u)^2) = a^2+a*b+b^2/3 := by
  let F := fun u : ℝ ↦ a^2*u + a*b*u^2 + b^2*u^3/3
  have der (u : ℝ) : HasDerivAt F ((a+b*u)^2) u := by
    dsimp only [F]
    convert ((((hasDerivAt_id u).const_mul (a^2)).add
      (((hasDerivAt_id u).pow 2).const_mul (a*b))).add
      ((((hasDerivAt_id u).pow 3).const_mul (b^2)).div_const 3)) using 1
    all_goals try funext x
    all_goals simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ der u)
    ((by fun_prop : Continuous (fun u : ℝ ↦ (a+b*u)^2)).intervalIntegrable ..)]
  dsimp [F]; ring

private def primitivePoly (v : ℝ) : ℝ :=
  141334314041/131820000000 - 1033322419/633750000*v + 536691169/780000000*v^2

theorem linear_constant_exact :
    linearMomentConstant (13/10) (499/1000) =
      1+(Real.exp (13/5)*(342081169/2636400000)-141334314041/131820000000)/(499/1000) := by
  let p := fun v : ℝ ↦ (1-v)^2 + (1-v)*(499/1000*((13/10)*(1-v)-1))
    + (499/1000*((13/10)*(1-v)-1))^2/3
  have inner (v : ℝ) : (∫ u : ℝ in 0..1, ((1-v)+(499/1000)*u*((13/10)*(1-v)-1))^2) = p v := by
    dsimp only [p]
    rw [←integral_affine_sq (1-v) (499/1000*((13/10)*(1-v)-1))]
    apply intervalIntegral.integral_congr; intro u _; ring
  have der (v : ℝ) : HasDerivAt (fun v : ℝ ↦ Real.exp (2*(13/10)*v)*primitivePoly v)
      (Real.exp (2*(13/10)*v)*p v) v := by
    have hp := (((hasDerivAt_const v (141334314041/131820000000:ℝ)).sub
      ((hasDerivAt_id v).const_mul (1033322419/633750000))).add
      (((hasDerivAt_id v).pow 2).const_mul (536691169/780000000)))
    convert (((hasDerivAt_id v).const_mul (2*(13/10:ℝ))).exp.mul hp) using 1
    all_goals try funext x
    all_goals simp [p,primitivePoly]
    ring
  unfold linearMomentConstant
  simp_rw [inner]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ ↦ der v)
    ((by dsimp [p]; fun_prop : Continuous (fun v : ℝ ↦ Real.exp (2*(13/10)*v)*p v)).intervalIntegrable ..)]
  norm_num [primitivePoly]

theorem parameter_certificate :
    1 ≤ linearMomentConstant (13/10) (499/1000) ∧
    linearMomentConstant (13/10) (499/1000) < 237/100 ∧
    (237/100 : ℝ) < Real.exp (13/15) ∧
    Real.exp (13/15) = Real.exp (2*(13/10)/3) ∧
    1/3 < 1 - Real.log (linearMomentConstant (13/10) (499/1000))/(13/10) := by
  have lo := Real.sum_le_exp_of_nonneg (show (0:ℝ)≤13/15 by norm_num) 6
  have elo : (237/100:ℝ) < Real.exp (13/15) := by
    apply lt_of_lt_of_le _ lo; norm_num [Finset.sum_range_succ,Nat.factorial]
  have hi := Real.exp_bound' (show (0:ℝ)≤13/20 by norm_num) (by norm_num) (n:=7) (by decide)
  have u : Real.exp (13/20) ≤ 479/250 := by
    apply hi.trans; norm_num [Finset.sum_range_succ,Nat.factorial]
  have powbd := pow_le_pow_left₀ (Real.exp_pos _).le u 4
  rw [← Real.exp_nat_mul] at powbd
  norm_num at powbd
  have expge := Real.sum_le_exp_of_nonneg (show (0:ℝ)≤13/5 by norm_num) 4
  norm_num [Finset.sum_range_succ,Nat.factorial] at expge
  have lb : 1 ≤ linearMomentConstant (13/10) (499/1000) := by
    rw [linear_constant_exact]; linarith
  have ub : linearMomentConstant (13/10) (499/1000) < 237/100 := by
    rw [linear_constant_exact]; linarith
  have logbd := Real.log_lt_log (lt_of_lt_of_le zero_lt_one lb) (ub.trans elo)
  rw [Real.log_exp] at logbd
  refine ⟨lb, ub, elo, ?_, ?_⟩
  · norm_num
  · linarith

end Levinson.Young

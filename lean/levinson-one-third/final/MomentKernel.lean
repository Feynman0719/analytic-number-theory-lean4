import MomentIntegrand

noncomputable section
open Complex Set MeasureTheory Metric
namespace Levinson.Young

def parameterMain (R θ d : ℝ) : ℝ :=
  1+(∫ v : ℝ in 0..1, ∫ u : ℝ in 0..1,
    Real.exp (2*R*v)*((1-d*v)*(1+θ*R*u)-d*θ*u)^2)/θ

private def factor (R θ v u : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (((R:ℂ)-z)*v)*(1+(θ:ℂ)*((R:ℂ)-z)*u)

private def productIntegral (R θ : ℝ) (x y : ℝ) :=
  ∫ v : ℝ in 0..1, ∫ u : ℝ in 0..1,
    factor R θ v u (unitPoint x)*factor R θ v u (unitPoint y)

private theorem product_cont (R θ : ℝ) : Continuous (Function.uncurry (productIntegral R θ)) := by
  change Continuous (fun p : ℝ×ℝ ↦ ∫ v : ℝ in 0..1, ∫ u : ℝ in 0..1,
    factor R θ v u (unitPoint p.1)*factor R θ v u (unitPoint p.2))
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  dsimp [Function.uncurry,factor,unitPoint]; fun_prop

set_option maxHeartbeats 1600000 in
private theorem sampled_main_eq {Y θ : ℝ} (yp : 1<Y) (tp : 0<θ) (R x y : ℝ) :
    momentConstant Polynomial.X (Real.log Y) (Real.log (Y^θ)) (sampleShift (Real.log Y) R x)
      (sampleShift (Real.log Y) R y) = 1 + (1/(θ:ℂ))*productIntegral R θ x y := by
  rw [momentConstant_integral tp yp]
  simp only [residuePolynomial,Polynomial.derivative_X,Polynomial.eval_one,Polynomial.eval_X,ofReal_one]
  rw [mul_assoc]
  congr 2
  unfold productIntegral
  rw [←intervalIntegral.integral_mul_const]
  apply intervalIntegral.integral_congr; intro v _
  dsimp only
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro u _
  dsimp only [factor,sampleShift]
  rw [Real.log_rpow (by linarith : 0<Y)]
  push_cast
  have nz : (Real.log Y:ℂ)≠0 := ofReal_ne_zero.mpr (Real.log_pos yp).ne'
  rw [show (Complex.exp (((R:ℂ)-unitPoint x)*v)*(1+(θ:ℂ)*((R:ℂ)-unitPoint x)*u)) *
      (Complex.exp (((R:ℂ)-unitPoint y)*v)*(1+(θ:ℂ)*((R:ℂ)-unitPoint y)*u)) =
      Complex.exp ((((R:ℂ)-unitPoint x)*v)+(((R:ℂ)-unitPoint y)*v)) *
      ((1+(θ:ℂ)*((R:ℂ)-unitPoint x)*u)*(1+(θ:ℂ)*((R:ℂ)-unitPoint y)*u)) by rw [Complex.exp_add]; ring]
  congr 1
  · congr 1; field_simp; ring
  · field_simp; ring

theorem sampled_constant_cont {Y θ : ℝ} (yp : 1<Y) (tp : 0<θ) (R : ℝ) :
    Continuous (fun p : ℝ×ℝ ↦ momentConstant Polynomial.X (Real.log Y) (Real.log (Y^θ))
      (sampleShift (Real.log Y) R p.1) (sampleShift (Real.log Y) R p.2)) := by
  simp_rw [sampled_main_eq yp tp]
  exact continuous_const.add ((product_cont R θ).const_mul _)

private theorem factor_eval (R θ d v u : ℝ) :
    angular d (fun t ↦ factor R θ v u (unitPoint t)) =
      (Real.exp (R*v)*((1-d*v)*(1+θ*R*u)-d*θ*u):ℝ) := by
  have reg : Differentiable ℂ (factor R θ v u) := by unfold factor; fun_prop
  have sub' := (hasDerivAt_id (0:ℂ)).const_sub (R:ℂ)
  have der := (((sub'.mul_const (v:ℂ)).cexp).mul
    (((sub'.const_mul (θ:ℂ)).mul_const (u:ℂ)).const_add 1)).deriv
  rw [angular_cauchy _ reg.differentiableOn]
  change deriv (factor R θ v u) 0 = _ at der
  rw [der]; simp [factor]; ring

theorem differentiate_constant {Y θ : ℝ} (yp : 1<Y) (tp : 0<θ) (R d : ℝ) :
    angularPair d (fun x y ↦ momentConstant Polynomial.X (Real.log Y) (Real.log (Y^θ))
      (sampleShift (Real.log Y) R x) (sampleShift (Real.log Y) R y)) = (parameterMain R θ d:ℂ) := by
  simp_rw [sampled_main_eq yp tp]
  rw [angularPair_add_const _ _ ((product_cont R θ).const_mul _), angularPair_const_mul]
  change 1 + (1/(θ:ℂ))*angularPair d (fun x y ↦ ∫ v : ℝ in 0..1, ∫ u : ℝ in 0..1,
    factor R θ v u (unitPoint x)*factor R θ v u (unitPoint y)) = _
  rw [angularPair_integral]
  · unfold parameterMain
    push_cast
    rw [one_div,mul_comm (θ:ℂ)⁻¹,←div_eq_mul_inv]
    congr 2
    rw [←intervalIntegral.integral_ofReal]
    apply intervalIntegral.integral_congr; intro v _
    dsimp only
    rw [angularPair_integral]
    · rw [←intervalIntegral.integral_ofReal]; apply intervalIntegral.integral_congr; intro u _
      dsimp only
      rw [angularPair_product,factor_eval]
      push_cast
      rw [show 2*(R:ℂ)*v=(R:ℂ)*v+(R:ℂ)*v by ring,Complex.exp_add]
      ring
    · dsimp [factor,unitPoint]; fun_prop
  · apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    dsimp [Function.uncurry,factor,unitPoint]; fun_prop

end Levinson.Young

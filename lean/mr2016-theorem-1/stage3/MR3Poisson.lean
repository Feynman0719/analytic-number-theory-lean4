import MR3Distance
import Mathlib.Analysis.Fourier.Inversion

noncomputable section
set_option autoImplicit false
open Set Filter Complex MeasureTheory FourierTransform
namespace MR2016

def cauchyWeight (y : ℝ) : ℝ := (1+y^2)⁻¹/Real.pi

private def laplace (x : ℝ) : ℂ := (Real.exp (-(2*Real.pi)*|x|):ℝ)

private lemma laplace_integrable : Integrable laplace := by
  have left : IntegrableOn laplace (Iic 0) := by
    apply (integrableOn_exp_mul_Iic (by positivity : 0<2*Real.pi) 0).ofReal.congr_fun _ measurableSet_Iic
    intro x hx; simp [laplace,abs_of_nonpos (show x≤0 from hx)]
  have right : IntegrableOn laplace (Ioi 0) := by
    apply (integrableOn_exp_mul_Ioi (by linarith [Real.pi_pos] : -(2*Real.pi)<0) 0).ofReal.congr_fun _ measurableSet_Ioi
    intro x hx; simp [laplace,abs_of_pos (show 0<x from hx)]
  simpa using left.union right

lemma cauchyWeight_integrable : Integrable cauchyWeight :=
  integrable_inv_one_add_sq.div_const Real.pi

lemma cauchyWeight_mass : (∫ y : ℝ, cauchyWeight y)=1 := by
  unfold cauchyWeight
  rw [integral_div,integral_univ_inv_one_add_sq,div_self Real.pi_ne_zero]

private lemma fourier_laplace (y : ℝ) : 𝓕 laplace y = (cauchyWeight y:ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  let G := fun x : ℝ => Complex.exp (↑(-2*Real.pi*x*y)*I) • laplace x
  have hi : Integrable G := by
    refine laplace_integrable.norm.mono' (by dsimp [G,laplace]; fun_prop) (.of_forall fun x => ?_)
    simp [G,Complex.norm_exp]
  change (∫ x, G x) = _
  rw [←integral_add_compl measurableSet_Iic hi,compl_Iic]
  let a : ℂ := (2*Real.pi:ℝ)
  have pos : 0 < (a*(1-(y:ℂ)*I)).re := by simp [a,Complex.mul_re]; positivity
  have neg : (a*(-1-(y:ℂ)*I)).re < 0 := by simp [a,Complex.mul_re]; positivity
  have left : (∫ x in Iic 0, G x) = ∫ x : ℝ in Iic 0, Complex.exp ((a*(1-y*I))*x) := by
    apply setIntegral_congr_fun measurableSet_Iic; intro x hx
    simp only [G,laplace,abs_of_nonpos (show x≤0 from hx),smul_eq_mul,Complex.ofReal_exp,←Complex.exp_add]
    congr 1; dsimp [a]; push_cast; ring
  have right : (∫ x in Ioi 0, G x) = ∫ x : ℝ in Ioi 0, Complex.exp ((a*(-1-y*I))*x) := by
    apply setIntegral_congr_fun measurableSet_Ioi; intro x hx
    simp only [G,laplace,abs_of_pos (show 0<x from hx),smul_eq_mul,Complex.ofReal_exp,←Complex.exp_add]
    congr 1; dsimp [a]; push_cast; ring
  rw [left,right,integral_exp_mul_complex_Iic pos,integral_exp_mul_complex_Ioi neg]
  have ap : a≠0 := by dsimp [a]; exact_mod_cast (show 2*Real.pi≠0 by positivity)
  have dp : 1-(y:ℂ)*I ≠ 0 := by intro d; have := congrArg Complex.re d; simp [Complex.sub_re,Complex.mul_re] at this
  have dn : -1-(y:ℂ)*I ≠ 0 := by intro d; have := congrArg Complex.re d; simp [Complex.sub_re,Complex.mul_re] at this
  have dy : 1+(y:ℂ)^2≠0 := by exact_mod_cast (show 1+y^2≠0 by positivity)
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,cauchyWeight,Complex.ofReal_div,Complex.ofReal_inv,
    Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_pow]
  field_simp [ap,dp,dn,dy,Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  dsimp [a]; push_cast; ring_nf; simp [Complex.I_sq]

/-- The characteristic function in the angular-frequency convention. -/
theorem cauchy_character (u : ℝ) :
    (∫ y : ℝ, Complex.exp ((u*y:ℝ)*I)*(cauchyWeight y:ℂ)) = (Real.exp (-|u|):ℝ) := by
  have eq : 𝓕 laplace = fun y => (cauchyWeight y:ℂ) := funext fourier_laplace
  have hi : Integrable (𝓕 laplace) := eq ▸ cauchyWeight_integrable.ofReal
  have c : Continuous laplace := by unfold laplace; fun_prop
  have h := congrFun (c.fourierInv_fourier_eq laplace_integrable hi) (u/(2*Real.pi))
  rw [eq,Real.fourierInv_eq_fourier_neg,Real.fourier_real_eq_integral_exp_smul] at h
  have p : 0<2*Real.pi := by positivity
  convert h using 1
  · apply integral_congr_ae; filter_upwards with y
    rw [smul_eq_mul]; congr 3; field_simp
  · unfold laplace
    rw [abs_div,abs_of_pos p]; congr 2; field_simp

end MR2016

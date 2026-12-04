import MRContour
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
set_option autoImplicit false
open Complex MeasureTheory Set
namespace MR2016

def kernel (b u : ℝ) (s : ℂ) := Complex.exp ((s + u*I)^2 + b*(s+u*I))
lemma kernel_diff (b u : ℝ) : Differentiable ℂ (kernel b u) := by unfold kernel; fun_prop

lemma kernel_norm (x t b u : ℝ) : ‖kernel b u (point x t)‖ =
    Real.exp (x^2+b*x) * Real.exp (-(t+u)^2) := by
  rw [kernel,Complex.norm_exp, ← Real.exp_add]
  congr 1
  simp [pow_two,Complex.mul_re,Complex.add_re,Complex.add_im]; ring

def coeff (n : ℕ) : ℂ := ArithmeticFunction.vonMangoldt n
def term (t : ℝ) (n : ℕ) := LSeries.term coeff (point 2 t) n
def mass := ∑' n, ‖term 0 n‖
lemma term_sum (t : ℝ) : Summable (term t) :=
  ArithmeticFunction.LSeriesSummable_vonMangoldt (s := point 2 t) (by norm_num)
lemma density_series (t : ℝ) : ∑' n, term t n = density (point 2 t) := by
  have e := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
    (s := point 2 t) (by norm_num)
  change LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ)) _ = _
  simpa only [density,logDeriv_apply, neg_div] using e
lemma norm_term (t : ℝ) (n : ℕ) : ‖term t n‖ = ‖term 0 n‖ := by
  simp only [term,LSeries.norm_term_eq,point_re]
lemma density_two (t : ℝ) : ‖density (point 2 t)‖ ≤ mass := by
  rw [← density_series]
  simpa only [norm_term t,mass] using norm_tsum_le_tsum_norm ((term_sum t).norm)

def weight (b u : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (I*u*(Real.log n) - ((b:ℂ)-(Real.log n))^2/4)
def smoothSum (b u : ℝ) := ∑' n, coeff n * weight b u n
def gaussConst : ℂ := (Real.pi : ℂ)^(1/2:ℂ)
private def linear (b u j : ℝ) : ℂ := I*(2*(2+(u:ℂ)*I)+b-j)
private def constant (b u j : ℝ) : ℂ := (2+(u:ℂ)*I)^2 + b*(2+u*I)-2*j

private lemma product_eq (b u t : ℝ) (n : ℕ) :
    kernel b u (point 2 t)*term t n = coeff n * Complex.exp
      (-1 * (t:ℂ)^2 + linear b u (Real.log n)*t + constant b u (Real.log n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [term,coeff]
  rw [term,LSeries.term_of_ne_zero hn, Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
    ← Complex.natCast_log, div_eq_mul_inv, ← Complex.exp_neg, kernel, mul_left_comm,
    ← Complex.exp_add,point_eq]
  apply congrArg (coeff n * ·)
  apply congrArg Complex.exp
  unfold linear constant
  push_cast
  ring_nf
  simp [Complex.I_sq]; ring

private lemma gaussian_coefficient (b u : ℝ) (n : ℕ) :
    (∫ t : ℝ, kernel b u (point 2 t)*term t n) = gaussConst*(coeff n*weight b u n) := by
  simp_rw [product_eq]
  rw [integral_const_mul, integral_cexp_quadratic (b := (-1:ℂ)) (by norm_num)]
  simp only [neg_neg,div_one,gaussConst, weight]
  rw [mul_left_comm]
  apply congrArg (fun z : ℂ => gaussConst*z)
  apply congrArg (coeff n * ·)
  apply congrArg Complex.exp
  unfold constant linear
  push_cast
  ring_nf
  norm_num [Complex.I_sq, pow_succ]; ring

private lemma right_hasSum (b u : ℝ) :
    HasSum (fun n => gaussConst*(coeff n*weight b u n))
      (∫ t : ℝ, kernel b u (point 2 t)*density (point 2 t)) := by
  let F := fun n t => kernel b u (point 2 t)*term t n
  have hI (n : ℕ) : Integrable (F n) := by
    simp only [F,product_eq]
    exact (integrable_cexp_quadratic (b := 1) (by norm_num) _ _).const_mul _
  have hS : Summable (fun n => ∫ t : ℝ, ‖F n t‖) := by
    have h (n : ℕ) : (∫ t : ℝ, ‖F n t‖) = (∫ t : ℝ, ‖kernel b u (point 2 t)‖)*‖term 0 n‖ := by
      simp only [F,norm_mul,norm_term _ n,integral_mul_const]
    simpa only [h] using ((term_sum 0).norm.mul_left (∫ t : ℝ, ‖kernel b u (point 2 t)‖))
  have he := hasSum_integral_of_summable_integral_norm hI hS
  simpa only [F,tsum_mul_left,density_series,gaussian_coefficient] using he

lemma gauss_ne : gaussConst ≠ 0 := by
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))

lemma smooth_summable (b u : ℝ) : Summable (fun n => coeff n*weight b u n) :=
  (summable_mul_left_iff gauss_ne).mp (right_hasSum b u).summable

lemma right_inversion (b u : ℝ) :
    (∫ t : ℝ, kernel b u (point 2 t)*density (point 2 t)) = gaussConst*smoothSum b u := by
  simpa only [tsum_mul_left,smoothSum] using (right_hasSum b u).tsum_eq.symm

end MR2016

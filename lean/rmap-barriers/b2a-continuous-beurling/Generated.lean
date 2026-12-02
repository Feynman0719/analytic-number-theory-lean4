import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic
open MeasureTheory Set Complex Filter
noncomputable section
namespace B2
/-- Additive convolution powers in logarithmic coordinates. -/
def convPow (μ : Measure ℝ) : ℕ → Measure ℝ
| 0 => Measure.dirac 0
| n+1 => (convPow μ n) ∗ μ
instance pow_sfinite (μ : Measure ℝ) [SFinite μ] (n : ℕ) : SFinite (convPow μ n) := by
  induction n with
  | zero => change SFinite (Measure.dirac (0:ℝ)); infer_instance
  | succ n ih => unfold convPow Measure.conv; infer_instance
def coeffE (n : ℕ) := ENNReal.ofReal (1/(n.factorial:ℝ))
def generated (μ : Measure ℝ) : Measure ℝ := Measure.sum (fun n ↦ coeffE n • convPow μ n)
def kernel (s : ℂ) (t : ℝ) := Complex.exp (-s*t)
@[fun_prop] lemma kernel_cont (s) : Continuous (kernel s) := by unfold kernel; fun_prop
lemma kernel_add (s : ℂ) (a b : ℝ) : kernel s (a+b) = kernel s a * kernel s b := by
  simp [kernel,mul_add,Complex.exp_add]
lemma kernel_norm (s : ℂ) (x : ℝ) : ‖kernel s x‖ = Real.exp (-s.re*x) := by
  simp [kernel,Complex.norm_exp,Complex.mul_re]
def lap (μ : Measure ℝ) (s : ℂ) := ∫ x, kernel s x ∂μ

private lemma pow_int {K : Type*} [RCLike K] {μ : Measure ℝ} [SFinite μ]
    {g : ℝ → K} (hc : Continuous g) (ha : ∀ x y, g (x+y)=g x*g y)
    (hi : Integrable g μ) (n : ℕ) : Integrable g (convPow μ n) := by
  induction n with
  | zero => exact integrable_dirac (by simp)
  | succ n ih =>
    change Integrable g (Measure.map _ _)
    apply (integrable_map_measure hc.aestronglyMeasurable (by fun_prop)).mpr
    simpa only [Function.comp_def,ha] using ih.mul_prod hi

private lemma pow_eval {K : Type*} [RCLike K] {μ : Measure ℝ} [SFinite μ]
    {g : ℝ → K} (hc : Continuous g) (hz : g 0=1)
    (ha : ∀ x y, g (x+y)=g x*g y) (n : ℕ) :
    ∫ x, g x ∂(convPow μ n) = (∫ x, g x ∂μ)^n := by
  induction n with
  | zero => simp [convPow,hz]
  | succ n ih =>
    change ∫ x, g x ∂Measure.map _ _ = _
    rw [integral_map (by fun_prop) hc.aestronglyMeasurable]
    simp_rw [ha]; rw [integral_prod_mul,ih,pow_succ]

lemma generated_int {μ : Measure ℝ} [SFinite μ] {s : ℂ} (h : Integrable (kernel s) μ) :
    Integrable (kernel s) (generated μ) := by
  apply integrable_sum_measure
  · intro n; exact (pow_int (kernel_cont _) (kernel_add _) h n).smul_measure ENNReal.ofReal_ne_top
  · let g := fun x ↦ ‖kernel s x‖
    apply (Real.summable_pow_div_factorial (∫ x, g x ∂μ)).congr
    intro n
    rw [integral_smul_measure]
    change _ = (coeffE n).toReal • (∫ x, g x ∂convPow μ n)
    rw [pow_eval (kernel_cont s).norm (by simp [kernel])
      (fun x y ↦ by simp [kernel_add])]
    simp [g,coeffE,div_eq_inv_mul]
theorem generated_lap {μ : Measure ℝ} [SFinite μ] {s : ℂ} (h : Integrable (kernel s) μ) :
    lap (generated μ) s = Complex.exp (lap μ s) := by
  unfold lap generated
  rw [integral_sum_measure (generated_int h), Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  apply tsum_congr
  intro n
  rw [integral_smul_measure,pow_eval (kernel_cont s) (by simp [kernel]) (kernel_add s)]
  simp [coeffE,Complex.real_smul,div_eq_inv_mul]
end B2

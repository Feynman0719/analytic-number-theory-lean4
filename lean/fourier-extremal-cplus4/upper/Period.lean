import Mass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
open Real MeasureTheory Set Polynomial
noncomputable section
namespace SplineGap
def polyTerm (a : ℤ × ℤ) : ℝ[X] := Polynomial.C ((a.2:ℝ)/10^15) * Chebyshev.T ℝ a.1
def P : ℝ[X] := (terms.map polyTerm).sum
def D (θ : ℝ) := ∑' n : ℤ, sinc (π * (θ/(2*π) + n)) ^ 14
theorem D_nonnegative (θ : ℝ) : 0 ≤ D θ := tsum_nonneg fun _ => by positivity
theorem scaledExpansion (v : ℝ) :
    28 * F (28*v) = P.eval (cos (2*π*v)) * sinc (π*v)^14 := by
  rw [F_expansion]
  unfold P
  generalize terms = l
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons, Complex.add_re,eval_add,mul_add,add_mul]
    rw [ih]
    rw [add_left_inj]
    simp only [polyTerm,eval_mul,eval_C,Chebyshev.T_real_cos,wave,phase]
    rw [show 2*π*(28*v)/28/2 = π*v by ring]
    rw [show 2*π*(28*v)/28*(a.1:ℝ) = (a.1:ℝ)*(2*π*v) by ring]
    generalize (a.1:ℝ)*(2*π*v) = θ
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    norm_num [Complex.mul_re,Complex.mul_im,← Complex.ofReal_pow]
    rw [← Complex.ofReal_cos,Complex.ofReal_re]
    ring

private theorem polyPeriodic (x : ℝ) (n : ℤ) :
    P.eval (cos (2*π*(x+n))) = P.eval (cos (2*π*x)) := by
  rw [show 2*π*(x+n) = 2*π*x+n*(2*π) by ring, cos_add_int_mul_two_pi]

theorem densityEven (θ : ℝ) : D (-θ) = D θ := by
  unfold D
  rw [← Equiv.tsum_eq (Equiv.neg ℤ) (fun n : ℤ => sinc (π * (-θ/(2*π) + n))^14)]
  congr 1
  ext n
  simp only [Equiv.neg_apply,Int.cast_neg]
  rw [show π * (-θ/(2*π) + -(n:ℝ)) = -(π*(θ/(2*π)+n)) by ring,sinc_neg]

private theorem fold {f : ℝ → ℝ} (hi : Integrable f) (hn : ∀ x, 0 ≤ f x) :
    ∫ x, f x = ∫ v in (0:ℝ)..1, ∑' n : ℤ, f (v+n) := by
  have hs := hi.hasSum_intervalIntegral_comp_add_int
  rw [← hs.tsum_eq]
  simp only [intervalIntegral.integral_of_le zero_le_one]
  apply integral_tsum_of_summable_integral_norm
  · intro n
    exact (hi.comp_add_right (n:ℝ)).integrableOn
  · simpa only [Real.norm_eq_abs,abs_of_nonneg (hn _),intervalIntegral.integral_of_le zero_le_one]
      using hs.summable

theorem periodOne : M = ∫ v in (0:ℝ)..1, |P.eval (cos (2*π*v))| * D (2*π*v) := by
  let h := fun v : ℝ => 28 * |F (28*v)|
  have hi : Integrable h := (F_integrable.abs.comp_mul_left' (by norm_num : (28:ℝ) ≠ 0)).const_mul 28
  have eq : M = ∫ x, h x := by
    simp only [h, integral_const_mul, Measure.integral_comp_mul_left (fun x => |F x|) 28,
      smul_eq_mul,M]
    ring_nf
  rw [eq,fold hi (by intro x; dsimp [h]; positivity)]
  apply intervalIntegral.integral_congr
  intro v _
  have hh (n : ℤ) : h (v+n) =
      |P.eval (cos (2*π*v))| * sinc (π*(v+n))^14 := by
    calc
      _ = |28 * F (28*(v+n))| := by simp [h,abs_mul]
      _ = _ := by rw [scaledExpansion, abs_mul,abs_of_nonneg (by positivity : 0 ≤ sinc (π*(v+n))^14),polyPeriodic]
  simp_rw [hh]
  rw [tsum_mul_left]
  simp [D,pi_ne_zero]

theorem densityPeriod (θ : ℝ) : D (θ+2*π) = D θ := by
  unfold D
  conv_rhs => rw [← (Equiv.addRight (1:ℤ)).tsum_eq]
  congr 1
  ext n
  simp only [Equiv.coe_addRight,Int.cast_add,Int.cast_one]
  congr 3
  field_simp
  ; ring

def profile (θ : ℝ) := |P.eval (cos θ)| * D θ
theorem periodization : M = (1/π) * ∫ θ in (0:ℝ)..π, profile θ := by
  let f := fun v : ℝ => profile (2*π*v)
  have h : M = ∫ v in (0:ℝ)..1, f v := periodOne
  have hi : IntervalIntegrable f volume 0 1 := by
    by_contra hn
    exact massPositive.ne' (h.trans (intervalIntegral.integral_undef hn))
  have i₁ : IntervalIntegrable f volume 0 (1/2) := hi.mono_set (by
    rw [uIcc_of_le (by norm_num),uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc le_rfl (by norm_num))
  have i₂ : IntervalIntegrable f volume (1/2) 1 := hi.mono_set (by
    rw [uIcc_of_le (by norm_num),uIcc_of_le (by norm_num)]
    exact Icc_subset_Icc (by norm_num) le_rfl)
  have sym (v : ℝ) : f (1-v) = f v := by
    dsimp only [f,profile]
    rw [show 2*π*(1-v) = -(2*π*v)+2*π by ring, cos_add_two_pi,cos_neg,densityPeriod,densityEven]
  have half : (∫ v in (0:ℝ)..1/2, f v) = ∫ v in (1/2:ℝ)..1, f v := by
    calc
      _ = ∫ v in (0:ℝ)..1/2, f (1-v) := intervalIntegral.integral_congr (fun v _ => (sym v).symm)
      _ = _ := by rw [intervalIntegral.integral_comp_sub_left]; norm_num
  rw [h,← intervalIntegral.integral_add_adjacent_intervals i₁ i₂,←half]
  change (∫ v in (0:ℝ)..1/2, profile ((2*π)*v)) + _ = _
  rw [intervalIntegral.integral_comp_mul_left profile (by positivity : 2*π ≠ 0)]
  simp only [mul_zero,smul_eq_mul]
  rw [show 2*π*(1/2) = π by ring]
  ring
end SplineGap

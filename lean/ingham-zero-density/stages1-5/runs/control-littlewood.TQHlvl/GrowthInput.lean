import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Calculus.LogDeriv

/- The entire completion of (s−1)ζ(s) allows all three logarithmic derivatives
   to be estimated with the same disk lemma, including the real center. -/
open Complex Metric Set Filter MeasureTheory Asymptotics Topology ArithmeticFunction
noncomputable section
namespace ClassicalZFR
variable {s z : ℂ} {x : ℝ}
abbrev frac : ℝ → ℂ := ofReal ∘ Int.fract
abbrev tail := (Ioi 1).indicator frac

lemma frac_bound x : ‖frac x‖ ≤ 1 := by
  simpa [frac,Int.abs_fract] using (Int.fract_lt_one x).le
abbrev remainder (z:ℂ) := ∫ x in Ioi (1:ℝ), (x:ℂ)^(-z-1)*frac x
lemma tail_smooth (hs : s.re<0) : DifferentiableAt ℂ (mellin tail) s := by
  have hb x : ‖tail x‖ ≤ 1 := (norm_indicator_le_norm_self frac x).trans (frac_bound x)
  apply mellin_differentiableAt_of_isBigO_rpow (a:=0) (b:=s.re-1)
  · exact (locallyIntegrableOn_const (1:ℂ)).mono (by measurability) (by simpa using Eventually.of_forall hb)
  · exact isBigO_of_le _ (by simpa using hb)
  · assumption
  · apply IsBigO.of_bound'
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with x (hx:x<1)
    simp [tail,hx.not_gt]
  · linarith

lemma remainder_eq : remainder = fun z => mellin tail (-z) := by
  funext z; rw [mellin,tail,←indicator_smul,setIntegral_indicator measurableSet_Ioi];simp;rfl

lemma entireFormula (hs : 0 < s.re) : riemannZeta₁ s = s * (1-(s-1)*remainder s) := by
  apply (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd (isOpen_re_gt 0)).eqOn_of_preconnected_of_eventuallyEq
    (DifferentiableOn.analyticOnNhd (by intro z hz; have := tail_smooth (s:=-z) (by simpa using hz); rw [remainder_eq]; fun_prop) (isOpen_re_gt 0))
    (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by norm_num) _ hs
  filter_upwards [(isOpen_re_gt 1).mem_nhds (x:=2) (by norm_num)] with z hz
  have h := LSeries_eq_mul_integral' 1 zero_le_one hz (by simp; rfl)
  simp [LSeries_one_eq_riemannZeta hz] at h
  have hi := integral_Ioi_cpow_of_lt (a := -z) (by simpa) zero_lt_one
  simp [← neg_sub z 1,neg_add_eq_sub,-neg_sub] at hi
  suffices riemannZeta z = z*((z-1)⁻¹-remainder z) by
    have hn : z≠1 := by grind [one_re]
    grind [riemannZeta_eq_inv_sub_mul hn]
  rw [h, ← hi, ← integral_sub
    (integrableOn_Ioi_cpow_of_lt (by simpa) zero_lt_one)
    ((integrableOn_Ioi_cpow_of_lt (by simp;linarith) zero_lt_one).mul_bdd
      (by fun_prop : Measurable frac).aestronglyMeasurable (.of_forall frac_bound))]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx0 : 0<x := zero_lt_one.trans hx
  have hxC := ofReal_ne_zero.mpr hx0.ne'
  simp [frac, Int.fract, ← Int.natCast_floor_eq_floor hx0.le,
    neg_add_eq_sub,cpow_neg, cpow_sub _ _ hxC]; field [hxC]

lemma mellin_bound (hs : 0 < s.re) : ‖remainder s‖ ≤ 1 / s.re := by
  have he : -s.re - 1 < -1 := by linarith
  refine (norm_integral_le_of_norm_le (integrableOn_Ioi_rpow_of_lt he zero_lt_one) ?_).trans_eq ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    grw [norm_mul,frac_bound]
    simp [norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hx)]
  · simp [integral_Ioi_rpow_of_lt he zero_lt_one]

lemma growth (h : 1/2≤z.re) : ‖riemannZeta₁ z‖≤(2*‖z‖+2)^2 := by
  have hp : 0<z.re := by linarith
  grw [entireFormula hp,norm_mul,norm_sub_le,norm_mul,norm_sub_le,mellin_bound hp,←h];norm_num
  nlinarith [norm_nonneg z]

end ClassicalZFR

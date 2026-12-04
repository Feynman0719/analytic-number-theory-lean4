import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
open Real MeasureTheory Set Filter FourierTransform
noncomputable section
namespace CMQR

def mass (f : ℝ → ℂ) : ℝ := ∫ x, ‖f x‖

structure Admissible (f : ℝ → ℂ) : Prop where
  intg : Integrable f
  nonzero : 0 < mass f
  realHat : ∀ t, (𝓕 f t).im = 0

def weight (t : ℝ) := exp (π*t)
def gain (k : ℝ) (f : ℝ → ℂ) (t : ℝ) : ℝ :=
  let y := (𝓕 f t).re
  if t ≤ 0 then y * weight t else -(max (-y) 0 + k * max y 0) * weight t

/-- The finite scores. A divergent nonnegative penalty contributes minus infinity
and therefore supplies no real lower bound on the supremum. -/
def scores (k : ℝ) : Set ℝ :=
  {r | ∃ f, Admissible f ∧ Integrable (gain k f) ∧ r = (2*π/mass f)*(∫ t, gain k f t)}

def C (k : ℝ) : ℝ := sSup (scores k)
def D (k : ℝ) : ℝ := (C k ^ 2)⁻¹

theorem weakDualScore {k B : ℝ} {q : ℝ → ℝ} (hq : Integrable q)
    (box : ∀ t, if t ≤ 0 then q t = weight t else -k*weight t ≤ q t ∧ q t ≤ weight t)
    (bound : ∀ x, ‖𝓕 (fun t => (q t : ℂ)) x‖ ≤ B)
    {r : ℝ} (hr : r ∈ scores k) : r ≤ 2*π*B := by
  obtain ⟨f,hf,hi,rfl⟩ := hr
  let v := fun t => (q t : ℂ)
  have hv : Integrable v := hq.ofReal
  have hc : Continuous (𝓕 f) := VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ hf.intg
  have hpair : Integrable (fun t => v t * 𝓕 f t) :=
    hv.mul_bdd hc.aestronglyMeasurable (Eventually.of_forall (Real.norm_fourier_le_integral_norm f))
  have swap : (∫ t, (𝓕 v t) • f t) = ∫ t, v t • (𝓕 f t) := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hv hf.intg)
  have point (t : ℝ) : gain k f t ≤ (v t * 𝓕 f t).re := by
    simp only [v, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    by_cases ht : t ≤ 0
    · simp [gain,ht,show q t = weight t by simpa [ht] using box t,mul_comm]
    · have hb : -k*weight t ≤ q t ∧ q t ≤ weight t := by simpa [ht] using box t
      rcases le_total 0 (𝓕 f t).re with hy | hy
      · simp only [gain,ht,ite_false,max_eq_right (neg_nonpos.mpr hy),max_eq_left hy,zero_add]
        nlinarith only [mul_le_mul_of_nonneg_right hb.1 hy]
      · simp only [gain,ht,ite_false,max_eq_left (neg_nonneg.mpr hy),max_eq_right hy,mul_zero,add_zero,neg_neg]
        nlinarith only [mul_le_mul_of_nonpos_right hb.2 hy]
  have aux : (∫ t, gain k f t) ≤ B * mass f := calc
    _ ≤ ∫ t, (v t * 𝓕 f t).re := integral_mono hi hpair.re point
    _ = (∫ t, v t * 𝓕 f t).re := by simpa only [← RCLike.re_eq_complex_re] using integral_re hpair
    _ ≤ ‖∫ t, v t * 𝓕 f t‖ := Complex.re_le_norm _
    _ = ‖∫ t, (𝓕 v t) * f t‖ := by simpa only [smul_eq_mul] using congrArg norm swap.symm
    _ ≤ ∫ t, B*‖f t‖ := norm_integral_le_of_norm_le (hf.intg.norm.const_mul B) (Eventually.of_forall fun t => by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (bound t) (norm_nonneg _))
    _ = _ := integral_const_mul _ _
  calc
    _ ≤ (2*π/mass f)*(B*mass f) := mul_le_mul_of_nonneg_left aux (by positivity [hf.nonzero])
    _ = _ := by field_simp [hf.nonzero.ne']

theorem weakDual {k B : ℝ} {q : ℝ → ℝ} (hq : Integrable q)
    (box : ∀ t, if t ≤ 0 then q t = weight t else -k*weight t ≤ q t ∧ q t ≤ weight t)
    (bound : ∀ x, ‖𝓕 (fun t => (q t : ℂ)) x‖ ≤ B) : C k ≤ 2*π*B := by
  by_cases hn : (scores k).Nonempty
  · exact csSup_le hn fun _ => weakDualScore hq box bound
  · rw [C,Set.not_nonempty_iff_eq_empty.mp hn,Real.sSup_empty]
    exact mul_nonneg (by positivity) ((norm_nonneg _).trans (bound 0))
end CMQR

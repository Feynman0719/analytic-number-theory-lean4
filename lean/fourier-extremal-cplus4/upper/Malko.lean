import LaplaceBounds
import Mathlib.Analysis.Analytic.Order
open Real MeasureTheory
noncomputable section
namespace SplineGap

abbrev CriticalZero := {s : ℂ // riemannZeta s = 0 ∧ 0 < s.re ∧ s.re < 1}
abbrev PrimeIndex := {n : ℕ // n.Prime}
def primeWeight (x r : ℝ) := W (log (r/scaleA x)/scaleU x)/sqrt r
def primeTerm (x : ℝ) (p : PrimeIndex) := log (p.val:ℝ)*primeWeight x p.val
def powerTerm (x : ℝ) (pk : PrimeIndex × ℕ) :=
  log (pk.1.val:ℝ)*primeWeight x ((pk.1.val:ℝ)^(pk.2+2))
def spectralTerm (x : ℝ) (ρ : CriticalZero) :=
  (analyticOrderNatAt riemannZeta ρ.val:ℝ)*F (scaleU x/(2*π)*ρ.val.im)
def signedTerm (x : ℝ) (ρ : CriticalZero) :=
  spectralTerm x ρ*cos (ρ.val.im*log (scaleA x))
-- The explicit formula and the three analytic sum estimates are imported.
-- The scales, main and trivial-zero terms and numerical errors are proved locally.
structure MalkoAt (x : ℝ) : Prop where
  primes_sum : Summable (primeTerm x)
  powers_sum : Summable (powerTerm x)
  zeros_sum : Summable (signedTerm x)
  zero_norm_sum : Summable (fun ρ => |spectralTerm x ρ|)
  explicit_formula : (∑' p, primeTerm x p) + (∑' pk, powerTerm x pk) =
    scaleY x * laplaceW (scaleU x/2) - scaleU x*(∑' ρ, signedTerm x ρ) -
      scaleU x*(∑' j, trivialTerm x j)
  zero_estimate : scaleU x*(∑' ρ, |spectralTerm x ρ|) ≤
    M*log (1/scaleU x)+rawZeroError (scaleU x/(2*π))
  exterior_estimate : ¬ Gap x → (∑' p, primeTerm x p) ≤
    4*(1+radius*scaleU x/log x)*exp (3*radius*scaleU x/2)*(scaleY x*T+riseBound)
  power_estimate : ∀ w : ℝ, (∀ t : ℝ, |W t| ≤ w) →
    (∑' pk, powerTerm x pk) ≤ 4*w*(log x+1)^2*(1+2*radius*log x)*exp (-log x/2)

def MalkoInput : Prop := RiemannHypothesis → ∀ x : ℝ, X ≤ x → MalkoAt x

theorem analyticTransfer (source : MalkoInput) (rh : RiemannHypothesis) :
    EmptyIntervalEstimate M K := by
  intro x hx hn
  have a := source rh x hx
  obtain ⟨hu,hu',hY,hYu,hfloor,hlog,_⟩ := scaleEstimates hx
  have hL := largeLog hx
  have hp := (a.power_estimate _ W_sup).trans (powerMajorant hL)
  have he := (a.exterior_estimate hn).trans (exteriorMajorant hu.le hu' hY hYu hL)
  have hs (ρ : CriticalZero) : signedTerm x ρ ≤ |spectralTerm x ρ| := by
    unfold signedTerm
    calc
      _ ≤ |spectralTerm x ρ*cos (ρ.val.im*log (scaleA x))| := le_abs_self _
      _ ≤ _ := by rw [abs_mul]; simpa using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg (spectralTerm x ρ))
  have hz := mul_le_mul_of_nonneg_left (a.zeros_sum.tsum_le_tsum hs a.zero_norm_sum) hu.le
  have hz' := (hz.trans a.zero_estimate).trans (add_le_add
    (mul_le_mul_of_nonneg_left hlog massPositive.le) (scaledZeroError hu hu'))
  have htr := trivialContribution hx
  have hm := (mainEstimate hx).trans (add_le_add_right (mainErrorBound hu.le hY hu' hYu) _)
  have hlead := mul_le_mul_of_nonneg_right hfloor certifiedK.2.le
  unfold K at hlead ⊢
  exact ⟨hL, by linarith only [hlead,hm,a.explicit_formula,htr,hz',he,hp,zeroErrorBound,exteriorErrorBound]⟩
end SplineGap

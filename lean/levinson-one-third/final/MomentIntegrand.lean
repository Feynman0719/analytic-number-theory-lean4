import CauchyWindow
import Mathlib.Analysis.Calculus.Deriv.Star

noncomputable section
open Complex Set MeasureTheory Metric Filter
open scoped ComplexConjugate
namespace Levinson.Young

def sampleShift (L R : ℝ) (a : ℝ) := (unitPoint a-(R:ℂ))/(L:ℂ)
def zetaJet (L d : ℝ) (s : ℂ) := riemannZeta s+(d:ℂ)*deriv riemannZeta s/L
def weightedMoment (Y R θ d : ℝ) (w : ℝ → ℂ) :=
  ∫ t : ℝ in Y/4..2*Y, w t*(‖zetaJet (Real.log Y) d (sigma Y R+t*I)*
    mollifier Y R θ Polynomial.X (sigma Y R+t*I)‖^2 : ℝ)

private theorem offset_ne {L : ℝ} (lp : 0<L) {s z : ℂ} (h : s.re+1/L<1)
    (hz : ‖z‖≤1) : s+z/(L:ℂ)≠1 := by
  intro e
  have re := congrArg Complex.re e
  simp [Complex.div_ofReal_re] at re
  have rz := ((le_abs_self z.re).trans (abs_re_le_norm z)).trans hz
  linarith [div_le_div_of_nonneg_right rz lp.le]

@[fun_prop] private theorem zeta_on_circle_cont {L σ : ℝ} (lp : 0<L) (h : σ+1/L<1) (e : ℝ) :
    Continuous (fun p : ℝ×ℝ ↦ riemannZeta ((σ:ℂ)+(e*p.2:ℝ)*I+unitPoint p.1/L)) := by
  apply continuous_iff_continuousAt.mpr; intro p
  have nz := offset_ne (s:=(σ:ℂ)+(e*p.2:ℝ)*I) (z:=unitPoint p.1) lp
    (by simpa using h) (by simp [unitPoint])
  exact (differentiableAt_riemannZeta nz).continuousAt.comp
    (f:=fun p : ℝ×ℝ ↦ (σ:ℂ)+(e*p.2:ℝ)*I+unitPoint p.1/L) (by fun_prop)

private theorem zeta_cauchy {L : ℝ} (lp : 0<L) (d : ℝ) {s : ℂ} (h : s.re+1/L<1) :
    angular d (fun t ↦ riemannZeta (s+unitPoint t/L))=zetaJet L d s := by
  let f := fun z : ℂ ↦ riemannZeta (s+z/L)
  have df {z : ℂ} (hz : ‖z‖≤1) : HasDerivAt f (deriv riemannZeta (s+z/L)*(1/(L:ℂ))) z := by
    have hg : HasDerivAt (fun u : ℂ ↦ s+u/(L:ℂ)) (1/(L:ℂ)) z :=
      ((hasDerivAt_id z).div_const (L:ℂ)).const_add s
    have hzeta := (differentiableAt_riemannZeta (offset_ne (s:=s) (z:=z) lp h hz)).hasDerivAt
    exact hzeta.comp (h:=fun u : ℂ ↦ s+u/(L:ℂ)) z hg
  have reg : DifferentiableOn ℂ f (closedBall 0 1) :=
    fun z hz ↦ (df (mem_closedBall_zero_iff.mp hz)).differentiableAt.differentiableWithinAt
  rw [angular_cauchy (f:=f) d reg,(df (z:=0) (by simp)).deriv]
  simp [f,zetaJet]; ring

private theorem jet_conj (L d : ℝ) (s : ℂ) : zetaJet L d (conj s)=conj (zetaJet L d s) := by
  have symm : conj ∘ riemannZeta ∘ conj = riemannZeta := by funext z; simp [riemannZeta_conj]
  have H := congrFun (deriv_conj_conj (f:=riemannZeta)) (conj s)
  rw [symm] at H
  simpa [zetaJet,riemannZeta_conj, Function.comp_def] using
    congrArg (fun x : ℂ ↦ conj (riemannZeta s)+(d:ℂ)*x/L) H

private def tFactor (Y R θ : ℝ) (w : ℝ → ℂ) (t : ℝ) : ℂ :=
  w t*(‖mollifier Y R θ Polynomial.X (sigma Y R+t*I)‖^2:ℝ)

private theorem tFactor_cont (Y R θ : ℝ) {w : ℝ → ℂ} (cw : Continuous w) :
    Continuous (tFactor Y R θ w) := by
  have cm : Continuous (mollifier Y R θ Polynomial.X) := continuous_iff_continuousAt.mpr
    fun z ↦ (mollifier_analytic Y R θ Polynomial.X z).continuousAt
  unfold tFactor; fun_prop

private def sampledProduct (Y R θ : ℝ) (w : ℝ → ℂ) (x y t : ℝ) : ℂ :=
  tFactor Y R θ w t *
    (riemannZeta ((sigma Y R:ℂ)+(1*t:ℝ)*I+unitPoint x/Real.log Y)*
     riemannZeta ((sigma Y R:ℂ)+(-1*t:ℝ)*I+unitPoint y/Real.log Y))

private theorem sampled_cont {Y R θ : ℝ} {w : ℝ → ℂ} (cw : Continuous w)
    (lp : 0<Real.log Y) (h : sigma Y R+1/Real.log Y<1) :
    Continuous (fun p : (ℝ×ℝ)×ℝ ↦ sampledProduct Y R θ w p.1.1 p.1.2 p.2) :=
  ((tFactor_cont Y R θ cw).comp continuous_snd).mul
    (((zeta_on_circle_cont lp h 1).comp (f:=fun p : (ℝ×ℝ)×ℝ ↦ (p.1.1,p.2)) (by fun_prop)).mul
      ((zeta_on_circle_cont lp h (-1)).comp (f:=fun p : (ℝ×ℝ)×ℝ ↦ (p.1.2,p.2)) (by fun_prop)))

private theorem sampled_eq (Y R θ : ℝ) (w : ℝ → ℂ) (x y : ℝ) :
    youngMoment Y R θ Polynomial.X w (sampleShift (Real.log Y) R x) (sampleShift (Real.log Y) R y) =
      ∫ t : ℝ in Y/4..2*Y, sampledProduct Y R θ w x y t := by
  unfold youngMoment sampledProduct tFactor sampleShift sigma
  apply intervalIntegral.integral_congr; intro t _
  push_cast
  ring_nf

theorem sampled_moment_cont {Y R θ : ℝ} {w : ℝ → ℂ} (cw : Continuous w)
    (lp : 0<Real.log Y) (h : sigma Y R+1/Real.log Y<1) :
    Continuous (fun p : ℝ×ℝ ↦ youngMoment Y R θ Polynomial.X w
      (sampleShift (Real.log Y) R p.1) (sampleShift (Real.log Y) R p.2)) := by
  simp_rw [sampled_eq]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (sampled_cont cw lp h) _ _

theorem differentiate_integrand {Y R θ : ℝ} (d : ℝ) {w : ℝ → ℂ} (cw : Continuous w)
    (lp : 0<Real.log Y) (h : sigma Y R+1/Real.log Y<1) :
    angularPair d (fun x y ↦ youngMoment Y R θ Polynomial.X w
      (sampleShift (Real.log Y) R x) (sampleShift (Real.log Y) R y)) = weightedMoment Y R θ d w := by
  simp_rw [sampled_eq]
  rw [angularPair_integral _ _ _ (sampled_cont cw lp h)]
  unfold weightedMoment; apply intervalIntegral.integral_congr; intro t _
  dsimp only [sampledProduct]
  rw [angularPair_const_mul,angularPair_product]
  rw [zeta_cauchy lp d (by simpa using h),zeta_cauchy lp d (by simpa using h)]
  let s : ℂ := sigma Y R+t*I
  have neg : (sigma Y R:ℂ)+((-1:ℝ)*t:ℝ)*I = conj s := by simp [s]
  rw [neg,jet_conj]; simp only [one_mul]
  change tFactor Y R θ w t * (zetaJet _ d s * conj (zetaJet _ d s))=_
  rw [Complex.mul_conj, ←Complex.sq_norm]
  unfold tFactor; rw [norm_mul,mul_pow,Complex.ofReal_mul]; ring

end Levinson.Young

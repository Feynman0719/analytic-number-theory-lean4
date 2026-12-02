import MomentKernel
import LengthWindow
import Mathlib.Analysis.Complex.Liouville

noncomputable section
open Complex Set Filter MeasureTheory Metric
open scoped Topology
namespace Levinson.Young

/-- The real main term for the linear mollifier and Q(v)=1-v. -/
def linearMomentConstant (R θ : ℝ) : ℝ :=
  1 + (∫ v : ℝ in 0..1, Real.exp (2*R*v) *
    ∫ u : ℝ in 0..1, ((1-v) + θ*u*(R*(1-v)-1))^2) / θ

/-- The real main term for the linear mollifier and Q=1. -/
def plainMomentConstant (R θ : ℝ) : ℝ :=
  1 + (∫ v : ℝ in 0..1, Real.exp (2*R*v) *
    ∫ u : ℝ in 0..1, (1+θ*u*R)^2) / θ

theorem parameterMain_one (R θ : ℝ) : parameterMain R θ 1=linearMomentConstant R θ := by
  unfold parameterMain linearMomentConstant
  congr 2
  apply intervalIntegral.integral_congr; intro v _
  dsimp only
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro u _; dsimp only; ring

theorem parameterMain_zero (R θ : ℝ) : parameterMain R θ 0=plainMomentConstant R θ := by
  unfold parameterMain plainMomentConstant
  congr 2
  apply intervalIntegral.integral_congr; intro v _
  dsimp only
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro u _; dsimp only; ring

/-- A uniform bidisc error is carried through both differential operators.
The radius in the original variables is 1/log Y. -/
private theorem transfer_bound {Y θ R d B E : ℝ} (yp : 1<Y) (tp : 0<θ)
    (hr : |R|≤B) (hd : |d|≤B) (large : 2*(B+1)<Real.log Y) {w : ℝ → ℂ}
    (cw : Continuous w) (hE : 0≤E)
    (bound : ∀ α β : ℂ, ‖α‖≤(B+1)/Real.log Y → ‖β‖≤(B+1)/Real.log Y →
      ‖youngMoment Y R θ Polynomial.X w α β-momentConstant Polynomial.X (Real.log Y)
        (Real.log (Y^θ)) α β*(∫ t,w t)‖≤E) :
    ‖weightedMoment Y R θ d w-(parameterMain R θ d:ℂ)*(∫ t,w t)‖≤(1+B)^2*E := by
  have lp := Real.log_pos yp
  have h : sigma Y R+1/Real.log Y<1 := by
    unfold sigma
    have lo := (abs_le.mp hr).1
    have bd : (1-R)/Real.log Y<1/2 := (div_lt_iff₀ lp).mpr (by linarith)
    linarith only [show (1-R)/Real.log Y=1/Real.log Y-R/Real.log Y by ring,bd]
  let a := sampleShift (Real.log Y) R
  have cut (x : ℝ) : ‖a x‖≤(B+1)/Real.log Y := by
    change ‖(unitPoint x-(R:ℂ))/(Real.log Y:ℂ)‖≤_
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos lp]
    apply div_le_div_of_nonneg_right _ lp.le
    have b := norm_sub_le (unitPoint x) (R:ℂ)
    simp [unitPoint] at b
    linarith
  let f := fun x y ↦ youngMoment Y R θ Polynomial.X w (a x) (a y)
  let k := fun x y ↦ momentConstant Polynomial.X (Real.log Y) (Real.log (Y^θ)) (a x) (a y)
  let m := ∫ t,w t
  have err := angularPair_error (d:ℂ) (f:=f) (g:=fun x y ↦ m*k x y)
    (sampled_moment_cont cw lp h) ((sampled_constant_cont yp tp R).const_mul m)
    (fun x y ↦ by simpa only [mul_comm m] using bound (a x) (a y) (cut x) (cut y))
  change ‖angularPair _ f-angularPair _ (fun x y ↦ m*k x y)‖≤_ at err
  rw [angularPair_const_mul,show angularPair (d:ℂ) f=_ from differentiate_integrand d cw lp h,
    show angularPair (d:ℂ) k=_ from differentiate_constant yp tp R d,mul_comm m] at err
  apply err.trans
  rw [Complex.norm_real,Real.norm_eq_abs,pow_two, mul_assoc]
  have bpos := (abs_nonneg R).trans hr
  gcongr

theorem smooth_length_moments {θ B : ℝ} (tp : 0<θ) (th : θ<1/2) (bp : 0≤B) :
    ∃ J : ℕ, ∀ W : ℝ, 0≤W → ∃ C : ℝ, 0≤C ∧ ∀ᶠ Y : ℝ in atTop,
    ∀ {κ R d : ℝ} {w : ℝ → ℂ}, θ/2≤κ → κ≤θ → |R|≤B → |d|≤B →
    Window Y W J w → (∀ t∈Icc (Y/4) (2*Y), ‖w t‖≤1) →
    ‖weightedMoment Y R κ d w-(parameterMain R κ d:ℂ)*(∫ t,w t)‖≤C*Y/Real.log Y := by
  obtain ⟨J,est⟩ := young_lemma_three_length Polynomial.X (by simp) (by simp) tp th (by linarith : 0<B+1)
  refine ⟨J,?_⟩; intro W wp
  obtain ⟨C,cp,ev⟩ := est W wp
  refine ⟨(1+B)^2*C,by positivity,?_⟩
  filter_upwards [ev,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop (2*(B+1))] with Y ev yp big
  intro κ R d w lo hi rb db win wb
  have := transfer_bound yp ((half_pos tp).trans_le lo) rb db big win.smooth.continuous
    (by have := Real.log_pos yp; positivity) (ev lo hi win wb R)
  exact this.trans_eq (by ring)

open private mass_bound from ShiftedMoment
/-- The fixed-parameter estimates from the original Stage 2B interface. -/
theorem smooth_moments (R : ℝ) {θ : ℝ} (tp : 0<θ) (th : θ<1/2) :
    ∃ J : ℕ, ∀ W : ℝ, 0≤W → ∃ C D : ℝ, ∀ᶠ Y : ℝ in atTop, ∀ {w : ℝ → ℂ},
    Window Y W J w → (∀ t∈Icc (Y/4) (2*Y), ‖w t‖≤1) →
    ‖weightedMoment Y R θ 1 w-(linearMomentConstant R θ:ℂ)*(∫ t,w t)‖≤C*Y/Real.log Y ∧
    ‖weightedMoment Y R θ 0 w‖≤D*Y := by
  let B := max |R| 1
  have b1 : 1≤B := le_max_right .. 
  have br : |R|≤B := le_max_left ..
  obtain ⟨J,est⟩ := young_lemma_three Polynomial.X (by simp) (by simp) tp th (by linarith : 0<B+1)
  refine ⟨J,?_⟩; intro W wp
  obtain ⟨C,cp,ev⟩ := est W wp
  let A := (1+B)^2*C
  refine ⟨A,A+2*|plainMomentConstant R θ|,?_⟩
  filter_upwards [ev,eventually_gt_atTop (1:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop (2*(B+1))] with Y ev yp big
  intro w win wb
  have lp := Real.log_pos yp
  have y0 : 0<Y := by linarith
  have both (d : ℝ) (bd : |d|≤B) := transfer_bound yp tp br bd big win.smooth.continuous
    (by positivity) (ev win wb R)
  constructor
  · simpa only [parameterMain_one,A,mul_div_assoc,mul_assoc] using both 1 (by simpa using b1)
  · have e := both 0 (by simp; linarith)
    rw [parameterMain_zero] at e
    have m := mass_bound (f:=w) y0 (fun t ht ↦ by by_contra z; exact ht (win.supported z)) zero_le_one wb
    have tri := norm_add_le (weightedMoment Y R θ 0 w-(plainMomentConstant R θ:ℂ)*(∫ t,w t))
      ((plainMomentConstant R θ:ℂ)*(∫ t,w t))
    rw [sub_add_cancel,norm_mul,Complex.norm_real,Real.norm_eq_abs] at tri
    have loss : C*Y/Real.log Y≤C*Y := div_le_self (by positivity) (by linarith)
    dsimp only [A]; nlinarith only [tri,e,mul_le_mul_of_nonneg_left loss (sq_nonneg (1+B)),
      mul_le_mul_of_nonneg_left m (abs_nonneg (plainMomentConstant R θ))]

end Levinson.Young

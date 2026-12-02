import DoubleResidue
import LevinsonReduction
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
open Complex Set Filter Metric
open scoped Topology
namespace Levinson.Young

/-- Entire dependence on the sum of the two shifts, with exact value on the antidiagonal. -/
def shiftQuotient (L : ℝ) := -dslope (fun z : ℂ ↦ Complex.exp (-(L:ℂ)*z)) 0

theorem shiftQuotient_entire (L : ℝ) : Differentiable ℂ (shiftQuotient L) := by
  apply Differentiable.neg
  rw [← differentiableOn_univ, Complex.differentiableOn_dslope (univ_mem (f:=𝓝 (0:ℂ)))]
  fun_prop

theorem shiftQuotient_zero (L : ℝ) : shiftQuotient L 0=(L:ℂ) := by
  have d := (((hasDerivAt_id (0:ℂ)).const_mul (-(L:ℂ))).cexp)
  change -(dslope _ _ _) = _
  have hd : HasDerivAt (fun z : ℂ ↦ Complex.exp (-(L:ℂ)*z)) (-(L:ℂ)) 0 := by simpa using d
  rw [dslope_same]; exact congrArg Neg.neg hd.deriv |>.trans (neg_neg _)

theorem shiftQuotient_off (L : ℝ) {q : ℂ} (hq : q≠0) :
    shiftQuotient L q = (1-Complex.exp (-(L:ℂ)*q))/q := by
  simp [shiftQuotient,dslope_of_ne _ hq,slope_def_field]; ring

/-- Maximum modulus twice, with two independent complex variables. -/
theorem bidisc_bound {r R E : ℝ} (rp : 0<r) (Rp : 0<R) (f : ℂ → ℂ → ℂ)
    (hx : ∀ y ∈ closedBall 0 R, DiffContOnCl ℂ (fun x ↦ f x y) (ball 0 r))
    (hy : ∀ x ∈ sphere 0 r, DiffContOnCl ℂ (f x) (ball 0 R))
    (edge : ∀ x ∈ sphere 0 r, ∀ y ∈ sphere 0 R, ‖f x y‖≤E) :
    ∀ x ∈ closedBall 0 r, ∀ y ∈ closedBall 0 R, ‖f x y‖≤E := by
  intro x xx y yy
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hx y yy) _ (by rwa [closure_ball _ rp.ne'])
  intro z zz
  rw [frontier_ball _ rp.ne'] at zz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball (hy z zz) _ (by rwa [closure_ball _ Rp.ne'])
  rw [frontier_ball _ Rp.ne']; exact edge z zz


open MeasureTheory intervalIntegral

/-- Integrated derivative product occurring in the two residues, before division by log M. -/
def residuePolynomial (P : Polynomial ℝ) (m : ℝ) (α β : ℂ) : ℂ :=
  ∫ u : ℝ in 0..1, ((Complex.ofReal (P.derivative.eval u))+α*m*(Complex.ofReal (P.eval u)))*
                      ((Complex.ofReal (P.derivative.eval u))+β*m*(Complex.ofReal (P.eval u)))

private theorem poly_eval_cont (P : Polynomial ℝ) : Continuous (fun u : ℝ ↦ (Complex.ofReal (P.eval u))) :=
  Complex.continuous_ofReal.comp P.continuous

theorem residuePolynomial_expand (P : Polynomial ℝ) (m : ℝ) (α β : ℂ) :
    residuePolynomial P m α β =
      (∫ u : ℝ in 0..1, (Complex.ofReal (P.derivative.eval u))^2) +
      ((α+β)*m)*(∫ u : ℝ in 0..1, (Complex.ofReal (P.eval u))*(Complex.ofReal (P.derivative.eval u))) +
      (α*β*m^2)*(∫ u : ℝ in 0..1, (Complex.ofReal (P.eval u))^2) := by
  let p := fun u : ℝ ↦ (Complex.ofReal (P.eval u))
  let d := fun u : ℝ ↦ (Complex.ofReal (P.derivative.eval u))
  have pc : Continuous p := poly_eval_cont P
  have dc : Continuous d := poly_eval_cont P.derivative
  have idn (u : ℝ) : (d u+α*m*p u)*(d u+β*m*p u)=d u^2+((α+β)*m)*(p u*d u)+(α*β*m^2)*p u^2 := by ring
  unfold residuePolynomial
  change (∫ u in (0:ℝ)..1, (d u+α*m*p u)*(d u+β*m*p u))=_
  simp_rw [idn]
  rw [intervalIntegral.integral_add,intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] <;>
    apply Continuous.intervalIntegrable <;> fun_prop


theorem polynomial_cross_term {P : Polynomial ℝ} (p₀ : P.eval 0=0) (p₁ : P.eval 1=1) :
    (∫ u : ℝ in 0..1, (Complex.ofReal (P.eval u))*(Complex.ofReal (P.derivative.eval u)))=1/2 := by
  let f := fun u : ℝ ↦ P.eval u*P.eval u
  let d := fun u : ℝ ↦ P.eval u*P.derivative.eval u
  have der (u : ℝ) : HasDerivAt f (2*d u) u := by
    apply ((P.hasDerivAt u).mul (P.hasDerivAt u)).congr_deriv
    dsimp [d]; ring
  have ic : Continuous d := P.continuous.mul P.derivative.continuous
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1)
    (fun u _ ↦ der u) ((continuous_const.mul ic).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul] at H
  simp [f,p₀,p₁] at H
  have hd : ∫ u in (0:ℝ)..1, d u=1/2 := by linarith
  have eq : (∫ u in (0:ℝ)..1, (Complex.ofReal (P.eval u))*(Complex.ofReal (P.derivative.eval u))) =
      ((∫ u in (0:ℝ)..1, d u:ℝ):ℂ) := by
    simp only [d,← Complex.ofReal_mul,intervalIntegral.integral_ofReal]
  rw [eq,hd]; norm_num

theorem residue_swap {P : Polynomial ℝ} (p₀ : P.eval 0=0) (p₁ : P.eval 1=1)
    (m : ℝ) (α β : ℂ) :
    residuePolynomial P m α β-residuePolynomial P m (-β) (-α)=(α+β)*m := by
  rw [residuePolynomial_expand,residuePolynomial_expand,polynomial_cross_term p₀ p₁]; ring

def momentConstant (P : Polynomial ℝ) (L m : ℝ) (α β : ℂ) : ℂ :=
  1+shiftQuotient L (α+β)/m * residuePolynomial P m (-β) (-α)

/-- Algebraic and analytic cancellation of the two principal parts, in the normalization of Lemma 6. -/
theorem combine_main_dual {P : Polynomial ℝ} (p₀ : P.eval 0=0) (p₁ : P.eval 1=1)
    (L m : ℝ) (hm : m≠0) (α β : ℂ) (sep : α+β≠0) :
    (residuePolynomial P m α β-Complex.exp (-(L:ℂ)*(α+β))*residuePolynomial P m (-β) (-α))/
      ((α+β)*m) = momentConstant P L m α β := by
  rw [momentConstant,shiftQuotient_off _ sep]
  rw [show residuePolynomial P m α β = (α+β)*m+residuePolynomial P m (-β) (-α) from
    sub_eq_iff_eq_add.mp (residue_swap p₀ p₁ m α β)]
  field_simp [sep,Complex.ofReal_ne_zero.mpr hm]; ring

theorem momentConstant_antidiagonal (P : Polynomial ℝ) (L m : ℝ) (α : ℂ) :
    momentConstant P L m α (-α)=1+(L:ℂ)/m*residuePolynomial P m α (-α) := by
  simp [momentConstant,shiftQuotient_zero]

theorem momentConstant_path (P : Polynomial ℝ) (L m : ℝ) {a b : ℂ → ℂ}
    (da : Differentiable ℂ a) (db : Differentiable ℂ b) :
    Differentiable ℂ (fun z ↦ momentConstant P L m (a z) (b z)) := by
  simp only [momentConstant,residuePolynomial_expand]
  have h := (shiftQuotient_entire L).comp (da.add db)
  fun_prop


private theorem zeta_shift_integral (a b : ℝ) (g : ℝ → ℂ) (cg : Continuous g) (e : ℝ)
    {z : ℂ} (hz : ‖z‖<1/2) :
    DifferentiableAt ℂ (fun s : ℂ ↦ ∫ t : ℝ in a..b, g t*riemannZeta (1/2+s+(e*t:ℝ)*I)) z := by
  let r := (1/2-‖z‖)/2
  have rp : 0<r := by dsimp [r]; linarith
  let D := closedBall z r
  let S := uIcc a b
  let p := fun (s : ℂ) (t : ℝ) ↦ 1/2+s+(e*t:ℝ)*I
  have nz {s : ℂ} (hs : s∈D) (t : ℝ) : p s t≠1 := by
    have ds : ‖s-z‖≤r := by simpa [D,dist_eq_norm_sub] using hs
    have sn := norm_sub_norm_le s z
    intro h
    have v := congrArg Complex.re h
    simp [p] at v
    dsimp only [r] at ds
    linarith [le_trans (le_abs_self s.re) (abs_re_le_norm s)]
  let F := fun s t ↦ g t*riemannZeta (p s t)
  let G := fun s t ↦ g t*deriv riemannZeta (p s t)
  have fc {s : ℂ} (hs : s∈D) : Continuous (F s) := by
    apply cg.mul
    exact continuous_iff_continuousAt.mpr fun t ↦ (differentiableAt_riemannZeta (nz hs t)).continuousAt.comp (by dsimp [p]; fun_prop)
  have gc {s : ℂ} (hs : s∈D) : Continuous (G s) := by
    apply cg.mul
    exact continuous_iff_continuousAt.mpr fun t ↦ ((analyticOn_riemannZeta _ (nz hs t)).deriv.continuousAt.comp (by dsimp [p]; fun_prop))
  have cc : ContinuousOn (fun q : ℂ×ℝ ↦ G q.1 q.2) (D ×ˢ S) := by
    intro q hq
    apply ContinuousAt.continuousWithinAt
    apply (cg.continuousAt.comp continuous_snd.continuousAt).mul
    let path := fun q : ℂ×ℝ ↦ p q.1 q.2
    have cc : Continuous path := by dsimp [path,p]; fun_prop
    have hh : ContinuousAt (deriv riemannZeta) (path q) := (analyticOn_riemannZeta _ (nz hq.1 q.2)).deriv.continuousAt
    exact hh.comp cc.continuousAt
  have hd (s : ℂ) (hs : s∈D) (t : ℝ) : HasDerivAt (fun u ↦ F u t) (G s t) s := by
    have d := (differentiableAt_riemannZeta (nz hs t)).hasDerivAt.comp s
      (((hasDerivAt_id s).const_add (1/2)).add_const ((e*t:ℝ)*I))
    simpa [F,G,p,id_eq] using d.const_mul (g t)
  obtain ⟨B,hB⟩ := ((ProperSpace.isCompact_closedBall z r).prod (isCompact_uIcc (a:=a) (b:=b))).exists_bound_of_continuousOn cc
  have mem : z∈D := mem_closedBall_self rp.le
  have nh : D∈𝓝 z := closedBall_mem_nhds z rp
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=F) (F':=G) (bound:=fun _ ↦ B)
    nh (Filter.mem_of_superset nh fun s hs ↦ (fc hs).aestronglyMeasurable)
    ((fc mem).intervalIntegrable ..) ((gc mem).aestronglyMeasurable)
    (ae_of_all _ fun t ht s hs ↦ hB (s,t) ⟨hs,uIoc_subset_uIcc ht⟩)
    intervalIntegrable_const (ae_of_all _ fun t _ s hs ↦ hd s hs t)).2.differentiableAt

def youngMoment (X R θ : ℝ) (P : Polynomial ℝ) (w : ℝ → ℂ) (α β : ℂ) : ℂ :=
  ∫ t : ℝ in X/4..2*X, w t * (‖mollifier X R θ P (sigma X R +t*I)‖^2:ℝ) *
    riemannZeta (1/2+α+t*I)*riemannZeta (1/2+β-t*I)

theorem youngMoment_regular (X R θ : ℝ) (P : Polynomial ℝ) {w : ℝ → ℂ} (cw : Continuous w)
    {α β : ℂ} (ha : ‖α‖<1/2) (hb : ‖β‖<1/2) :
    DifferentiableAt ℂ (fun z ↦ youngMoment X R θ P w z β) α ∧
    DifferentiableAt ℂ (youngMoment X R θ P w α) β := by
  let g := fun t : ℝ ↦ w t * (‖mollifier X R θ P (sigma X R+t*I)‖^2:ℝ)
  have cm : Continuous (mollifier X R θ P) := continuous_iff_continuousAt.2 fun z ↦
    (mollifier_analytic X R θ P z).continuousAt
  have cg : Continuous g := by dsimp [g]; fun_prop
  have reg {q : ℂ} (hq : ‖q‖<1/2) (e : ℝ) : Continuous (fun t : ℝ ↦ riemannZeta (1/2+q+(e*t:ℝ)*I)) := by
    refine continuous_iff_continuousAt.mpr fun t ↦ (differentiableAt_riemannZeta ?_).continuousAt.comp (by fun_prop)
    intro he; have h := congrArg Complex.re he; simp at h
    linarith [le_trans (le_abs_self q.re) (abs_re_le_norm q)]
  constructor
  · have h := zeta_shift_integral (X/4) (2*X) _ (cg.mul (reg hb (-1))) 1 ha
    convert h using 1
    funext z; apply intervalIntegral.integral_congr; intro t _
    dsimp [youngMoment,g]; push_cast; ring_nf
  · have h := zeta_shift_integral (X/4) (2*X) _ (cg.mul (reg ha 1)) (-1) hb
    convert h using 1
    funext z; apply intervalIntegral.integral_congr; intro t _
    dsimp [youngMoment,g]; push_cast; ring_nf

/-- The error of the actual Stage 1 mollifier moment propagates from two circles
to their full product of closed discs with exactly the same constant. -/
theorem youngMoment_from_circles (X R θ L m : ℝ) (P : Polynomial ℝ) {w : ℝ → ℂ}
    (cw : Continuous w) (mass : ℂ) {r s E : ℝ} (rp : 0<r) (sp : 0<s)
    (rhalf : r<1/2) (shalf : s<1/2)
    (h : ∀ α ∈ sphere 0 r, ∀ β ∈ sphere 0 s,
      ‖youngMoment X R θ P w α β-momentConstant P L m α β*mass‖≤E) :
    ∀ α ∈ closedBall 0 r, ∀ β ∈ closedBall 0 s,
      ‖youngMoment X R θ P w α β-momentConstant P L m α β*mass‖≤E := by
  apply bidisc_bound rp sp _ _ _ h
  · intro β hβ
    apply DifferentiableOn.diffContOnCl
    intro a ha
    have aa : ‖a‖<1/2 := (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall ha)).trans_lt rhalf
    have bb : ‖β‖<1/2 := (mem_closedBall_zero_iff.mp hβ).trans_lt shalf
    exact ((youngMoment_regular X R θ P cw aa bb).1.sub
      (((momentConstant_path P L m differentiable_id (differentiable_const β)) a).mul_const mass)).differentiableWithinAt
  · intro α hα
    apply DifferentiableOn.diffContOnCl
    intro b hb
    have aa : ‖α‖<1/2 := (mem_closedBall_zero_iff.mp (sphere_subset_closedBall hα)).trans_lt rhalf
    have bb : ‖b‖<1/2 := (mem_closedBall_zero_iff.mp (closure_ball_subset_closedBall hb)).trans_lt shalf
    exact ((youngMoment_regular X R θ P cw aa bb).2.sub
      (((momentConstant_path P L m (differentiable_const α) differentiable_id) b).mul_const mass)).differentiableWithinAt


/-- The dual gamma prefactor on an entire height block. A normalized gamma ratio is
holomorphic and uniformly bounded in the shift variable on a fixed disc; Schwarz
then supplies the factor |α+β|. -/
theorem dual_ratio_shift {K : ℝ} (kp : 0<K) : ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop,
    ∀ α β : ℂ, ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X → ∀ t∈Icc (X/4) (2*X),
    ‖dualRatio (1/2+α+t*I) (1/2+β-t*I)-Complex.exp (-(Real.log X:ℂ)*(α+β))‖ ≤ C/Real.log X := by
  let D := 100+|Real.eulerMascheroniConstant|+‖Complex.log (Real.pi:ℂ)‖
  have D0 : 0<D := by dsimp [D]; positivity
  let B := Real.exp (2*D+Real.log 8)
  have bp : 0<B := Real.exp_pos _
  refine ⟨Real.exp (2*K)*(B+1)*(2*K),by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (64:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (8*K)] with X big lg
  intro α β ha hb t ht
  let a : ℂ := 1/2+α+t*I
  let b : ℂ := 1/2+β-t*I
  let T := X/8
  let q := α+β
  let L := Real.log X
  have lp : 0<L := by dsimp [L]; linarith
  have xp : 0<X := by linarith
  have tp : 2≤T := by dsimp [T]; linarith
  have T0 : 0<T := by linarith
  have small : K/L≤1/8 := (div_le_iff₀ lp).mpr (by dsimp [L]; linarith)
  have qn : ‖q‖≤2*K/L := (norm_add_le α β).trans (by change ‖α‖+‖β‖≤2*K/Real.log X; linarith [show 2*K/Real.log X=2*(K/Real.log X) by ring])
  have qsmall : ‖q‖<1 := by linarith [ha.trans small,hb.trans small,norm_add_le α β]
  let f := fun s : ℂ ↦ gammaRatio a b s*Complex.exp (-(L:ℂ)*s)
  have αre := abs_le.mp ((abs_re_le_norm α).trans (ha.trans small))
  have βre := abs_le.mp ((abs_re_le_norm β).trans (hb.trans small))
  have ar : 0<a.re := by dsimp only [a]; simp; linarith
  have br : 0<b.re := by dsimp only [b]; simp; linarith
  have f0 : f 0=1 := by simp [f,gammaRatio_zero ar br]
  have sector {s : ℂ} (hs : s∈ball 0 1) (z : ℂ) (zlow : t-1≤|z.im|) (zn : ‖z‖≤2*X+2)
      (u : ℝ) (hu : u∈Icc 0 1) :
      T/2 ≤ |((z+u*s)/2).im| ∧ ‖(z+u*s)/2‖≤10*T := by
    have sn := mem_ball_zero_iff.mp hs
    have un : ‖(u:ℂ)*s‖≤1 := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]; nlinarith [mul_le_mul_of_nonneg_left sn.le hu.1,hu.2]
    have ii := abs_sub_abs_le_abs_sub z.im (z+(u:ℂ)*s).im
    simp only [add_im,sub_add_cancel_left,abs_neg] at ii
    have iu := (abs_im_le_norm ((u:ℂ)*s)).trans un
    constructor
    · rw [Complex.div_ofNat_im,abs_div]; norm_num only [abs_of_pos (by norm_num : (0:ℝ)<2)]; dsimp [T]; linarith [ht.1]
    · rw [norm_div,Complex.norm_ofNat]; dsimp [T]; linarith [norm_add_le z ((u:ℂ)*s)]
  have Ta : ‖a‖≤2*X+2 := by
    have tn : ‖(t:ℂ)*I‖=t := by simp [Real.norm_eq_abs,abs_of_nonneg (by linarith [ht.1] : 0≤t)]
    dsimp only [a]; linarith [norm_add_le ((1/2:ℂ)+α) ((t:ℂ)*I),norm_add_le (1/2:ℂ) α,
      show ‖(1/2:ℂ)‖=1/2 by norm_num,ht.2,ha.trans small]
  have Tb : ‖b‖≤2*X+2 := by
    have tn : ‖(t:ℂ)*I‖=t := by simp [Real.norm_eq_abs,abs_of_nonneg (by linarith [ht.1] : 0≤t)]
    dsimp only [b]; linarith [norm_sub_le ((1/2:ℂ)+β) ((t:ℂ)*I),norm_add_le (1/2:ℂ) β,
      show ‖(1/2:ℂ)‖=1/2 by norm_num,ht.2,hb.trans small]
  have ai : t-1≤|a.im| := by simp [a]; linarith [le_abs_self (α.im+t), (abs_le.mp ((abs_im_le_norm α).trans (ha.trans small))).1]
  have bi : t-1≤|b.im| := by simp [b]; linarith [neg_abs_le (β.im-t), (abs_le.mp ((abs_im_le_norm β).trans (hb.trans small))).2]
  let U := ball (0:ℂ) 1
  have hol : DifferentiableOn ℂ f U := by
    intro s hs
    have nz (z : ℂ) (zl : t-1≤|z.im|) (zn : ‖z‖≤2*X+2) : (z+s).im≠0 := by
      have data := (sector hs z zl zn 1 (by simp)).1
      simpa [Complex.div_ofNat_im] using (show (z+s).im≠0 by intro e; simp [e] at data; linarith)
    have g (z : ℂ) (zl : t-1≤|z.im|) (zn : ‖z‖≤2*X+2) :=
      (gammaR_regular_im (nz z zl zn)).differentiableAt.comp s (by fun_prop : DifferentiableAt ℂ (fun s : ℂ ↦ z+s) s)
    exact ((((g a ai Ta).mul (g b bi Tb)).div_const _).mul (by fun_prop : DifferentiableAt ℂ (fun s : ℂ ↦ Complex.exp (-(L:ℂ)*s)) s)).differentiableWithinAt
  have fbound (s : ℂ) (hs : s∈U) : ‖f s‖≤B := by
    have sn := mem_ball_zero_iff.mp hs
    have ea := gamma_transport tp a s (sector hs a ai Ta)
    have eb := gamma_transport tp b s (sector hs b bi Tb)
    have gr : gammaRatio a b s = (Gammaℝ (a+s)/Gammaℝ a)*(Gammaℝ (b+s)/Gammaℝ b) := by unfold gammaRatio gammaPair; ring
    have lT : Real.log T=L-Real.log 8 := Real.log_div xp.ne' (by norm_num)
    have q1 := (abs_le.mp ((abs_re_le_norm s).trans sn.le)).1
    dsimp only [f]; rw [norm_mul,gr,norm_mul,Complex.norm_exp]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul ea eb (norm_nonneg _) (by positivity)) (Real.exp_pos _).le).trans
    rw [Real.rpow_def_of_pos T0,lT]
    change Real.exp ((L-Real.log 8)*(s.re/2))*Real.exp (D*‖s‖)*(Real.exp ((L-Real.log 8)*(s.re/2))*Real.exp (D*‖s‖))*Real.exp (-(L:ℂ)*s).re≤B
    simp only [neg_mul,neg_re,Complex.re_ofReal_mul,← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have log0 : 0≤Real.log 8 := Real.log_nonneg (by norm_num)
    nlinarith [mul_nonneg D0.le (sub_nonneg.mpr sn.le),mul_nonneg log0 (show 0 ≤ s.re+1 by linarith)]
  have maps : MapsTo f U (closedBall (f 0) (B+1)) := by
    intro s hs; rw [mem_closedBall,dist_eq_norm_sub,f0]; simpa using (norm_sub_le (f s) 1).trans (by simpa using add_le_add_left (fbound s hs) 1)
  have schwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hol maps (z:=-q) (by simpa [U,mem_ball_zero_iff] using qsmall)
  rw [dist_eq_norm_sub,f0,dist_zero_right,norm_neg,div_one] at schwarz
  have deq : dualRatio a b=gammaRatio a b (-q) := by
    rw [dualRatio,gammaRatio,show 1-b=a+-q by dsimp [a,b,q]; ring,show 1-a=b+-q by dsimp [a,b,q]; ring]
  have eq : dualRatio a b-Complex.exp (-(L:ℂ)*q)=Complex.exp (-(L:ℂ)*q)*(f (-q)-1) := by
    rw [deq]; dsimp only [f]; rw [mul_sub,← mul_assoc, mul_comm (Complex.exp (-(L:ℂ)*q)),mul_assoc,← Complex.exp_add]
    simp
  have e : ‖Complex.exp (-(L:ℂ)*q)‖≤Real.exp (2*K) := by
    rw [Complex.norm_exp,neg_mul,neg_re,Complex.re_ofReal_mul]
    apply Real.exp_le_exp.mpr
    nlinarith [(le_div_iff₀ lp).mp qn, mul_le_mul_of_nonneg_left ((abs_le.mp (abs_re_le_norm q)).1) lp.le]
  change ‖dualRatio a b-Complex.exp (-(L:ℂ)*q)‖≤_
  rw [eq,norm_mul]
  apply (mul_le_mul e (schwarz.trans (mul_le_mul_of_nonneg_left qn (by positivity))) (norm_nonneg _) (Real.exp_pos _).le).trans_eq
  ring


def degreeWeight (P : Polynomial ℝ) (M : ℝ) (i : ℕ) : ℂ :=
  (P.coeff (i+1):ℂ)/(Real.log M:ℂ)^(i+1)

def mollifierCoeff (P : Polynomial ℝ) (M : ℝ) (n : ℕ) : ℝ :=
  (ArithmeticFunction.moebius n:ℝ)*P.eval (Real.log (M/n)/Real.log M)/(n:ℝ)^(1/2:ℝ)

private theorem real_half_power (n : ℕ) :
    (((n:ℝ)^(1/2:ℝ):ℝ):ℂ)=(n:ℂ)^(1/2:ℂ) := by
  simpa using Complex.ofReal_cpow (Nat.cast_nonneg (α:=ℝ) n) (1/2:ℝ)

theorem mollifierCoeff_expand {M : ℝ} (mp : 0<M) (P : Polynomial ℝ) (p₀ : P.eval 0=0)
    {n : ℕ} (hn : n∈mollifierSupport M) :
    (mollifierCoeff P M n : ℂ)=∑ i ∈ Finset.range P.natDegree, degreeWeight P M i*cutCoeff M i n := by
  obtain ⟨np,nm⟩ := Finset.mem_Icc.mp hn
  have hc : (n:ℝ)≤M := (Nat.cast_le.mpr nm).trans (Nat.floor_le mp.le)
  have mu : ((ArithmeticFunction.moebius n : ℤ):ℂ)=(ArithmeticFunction.moebius : ArithmeticFunction ℂ) n := by simp
  have pz : P.coeff 0=0 := P.coeff_zero_eq_eval_zero.trans p₀
  rw [mollifierCoeff,Polynomial.eval_eq_sum_range,Finset.sum_range_succ',pz]
  simp only [zero_mul,add_zero,Finset.mul_sum,Finset.sum_div,Complex.ofReal_sum]
  apply Finset.sum_congr rfl; intro k _
  simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_intCast,real_half_power,degreeWeight,cutCoeff,logMonomial,ite_eq_left hc,dirPower_apply _ (by omega : n≠0),div_pow,mu]
  ring

def logPhase (n : ℕ) (t : ℝ) : ℂ := Complex.exp (-((Real.log n*t:ℝ):ℂ)*I)

theorem mollifier_on_line (X R θ t : ℝ) (P : Polynomial ℝ) :
    mollifier X R θ P (sigma X R+t*I)=∑ n ∈ mollifierSupport (X^θ), (mollifierCoeff P (X^θ) n : ℂ)*logPhase n t := by
  unfold mollifier mollifierSupport
  apply Finset.sum_congr rfl; intro n hn
  have np : 0<n := (Finset.mem_Icc.mp hn).1
  have nz : (n:ℂ)≠0 := by exact_mod_cast np.ne'
  rw [show (sigma X R:ℂ)+t*I+1/2-(sigma X R:ℂ)=1/2+t*I by ring,Complex.cpow_add _ _ nz,
      Complex.cpow_def_of_ne_zero nz (t*I),← Complex.ofReal_natCast n,←Complex.ofReal_log (Nat.cast_nonneg (α:=ℝ) n)]
  unfold mollifierCoeff logPhase
  push_cast
  rw [real_half_power,show -(Complex.log n*t)*I= -(Complex.log n*(t*I)) by ring,Complex.exp_neg]
  simp only [div_eq_mul_inv,mul_inv_rev]; ring

open private osc from TwistedDiagonal
private theorem logPhase_pair {h k : ℕ} (hp : 0<h) (kp : 0<k) (t : ℝ) :
    logPhase h t * (starRingEnd ℂ) (logPhase k t)=osc (Real.log ((h:ℝ)/k)) t := by
  dsimp only [logPhase,osc]
  rw [←Complex.exp_conj,←Complex.exp_add,Real.log_div (by exact_mod_cast hp.ne') (by exact_mod_cast kp.ne')]
  congr 1; simp only [Complex.ofReal_sub,Complex.ofReal_mul,map_mul,map_neg,Complex.conj_I,Complex.conj_ofReal]; ring

theorem mollifier_twists (X R θ t : ℝ) (P : Polynomial ℝ) (w : ℝ → ℂ) (α β : ℂ) :
    w t*(‖mollifier X R θ P (sigma X R+t*I)‖^2:ℝ)*riemannZeta (1/2+α+t*I)*riemannZeta (1/2+β-t*I)=
      ∑ h ∈ mollifierSupport (X^θ), ∑ k ∈ mollifierSupport (X^θ),
        (mollifierCoeff P (X^θ) h : ℂ)*(mollifierCoeff P (X^θ) k : ℂ)*zetaWave (1/2+α) (1/2+β) h k w t := by
  rw [mollifier_on_line,Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
  simp only [map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl; intro h hh
  apply Finset.sum_congr rfl; intro k hk
  rw [zetaWave,←logPhase_pair (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hk).1]; ring


private theorem zetaWave_integrable {T W : ℝ} {j : ℕ} {w : ℝ → ℂ} {a b : ℂ}
    (win : Window T W j w) (ar : a.re<1) (br : b.re<1) (h k : ℕ) : Integrable (zetaWave a b h k w) := by
  have supp : Function.support (zetaWave a b h k w) ⊆ Icc (T/4) (2*T) := by
    intro t ht; apply win.supported; intro zero
    exact ht (by simp [zetaWave,zero])
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_support_subset_isCompact isCompact_Icc supp)
  apply continuous_iff_continuousAt.mpr; intro t
  have ra : a+t*I≠1 := fun e ↦ by have h := congrArg Complex.re e; simp at h; linarith
  have rb : b-t*I≠1 := fun e ↦ by have h := congrArg Complex.re e; simp at h; linarith
  have z := ContinuousAt.comp (g:=riemannZeta) (f:=fun t : ℝ ↦ a+t*I) (differentiableAt_riemannZeta ra).continuousAt (by fun_prop : ContinuousAt (fun t : ℝ ↦ a+t*I) t)
  have z' := ContinuousAt.comp (g:=riemannZeta) (f:=fun t : ℝ ↦ b-t*I) (differentiableAt_riemannZeta rb).continuousAt (by fun_prop : ContinuousAt (fun t : ℝ ↦ b-t*I) t)
  exact ((by unfold osc; fun_prop : ContinuousAt (osc (Real.log ((h:ℝ)/k))) t).mul win.smooth.continuous.continuousAt).mul (z.mul z')

theorem moment_twisted_integrals {X W : ℝ} (xp : 0<X) {j : ℕ} {w : ℝ → ℂ} (win : Window X W j w)
    (R θ : ℝ) (P : Polynomial ℝ) (α β : ℂ) (ar : α.re<1/2) (br : β.re<1/2) :
    youngMoment X R θ P w α β =
      ∑ h ∈ mollifierSupport (X^θ), ∑ k ∈ mollifierSupport (X^θ),
        (mollifierCoeff P (X^θ) h : ℂ)*(mollifierCoeff P (X^θ) k : ℂ)*(∫ t, zetaWave (1/2+α) (1/2+β) h k w t) := by
  let S := mollifierSupport (X^θ)
  let c := fun h k ↦ (mollifierCoeff P (X^θ) h : ℂ)*(mollifierCoeff P (X^θ) k : ℂ)
  let a : ℂ := 1/2+α
  let b : ℂ := 1/2+β
  let f := fun t ↦ w t*(‖mollifier X R θ P (sigma X R+t*I)‖^2:ℝ)*riemannZeta (a+t*I)*riemannZeta (b-t*I)
  have reg (h k : ℕ) := (zetaWave_integrable (a:=a) (b:=b) win (by simp [a]; linarith) (by simp [b]; linarith) h k).const_mul (c h k)
  have ident (t) : f t=∑ h ∈ S, ∑ k ∈ S, c h k*zetaWave a b h k w t := mollifier_twists .. 
  have out (t : ℝ) (ht : t∉Icc (X/4) (2*X)) : f t=0 := by
    have v : w t=0 := Function.notMem_support.mp (fun hs ↦ ht (win.supported hs))
    simp [f,v]
  change (∫ t in X/4..2*X, f t)=_
  rw [intervalIntegral.integral_of_le (by linarith),←integral_Icc_eq_integral_Ioc,setIntegral_eq_integral_of_forall_compl_eq_zero out]
  simp_rw [ident]; rw [integral_finsetSum S (fun h _ ↦ integrable_finsetSum S fun k _ ↦ reg h k)]
  apply Finset.sum_congr rfl; intro h _
  rw [integral_finsetSum S (fun k _ ↦ reg h k)]
  simp only [MeasureTheory.integral_const_mul]; rfl

private def modelValue (P : Polynomial ℝ) (m : ℝ) (α : ℂ) (u : ℝ) : ℂ :=
  (Complex.ofReal (P.derivative.eval u))+α*m*(Complex.ofReal (P.eval u))

private theorem residue_degree_sum (P : Polynomial ℝ) (p₀ : P.eval 0=0) (p₁ : P.eval 1=1)
    {M : ℝ} (mp : 0<Real.log M) (x : ℝ) (α : ℂ) :
    (∑ i ∈ Finset.range P.natDegree, degreeWeight P M i*residueMonomial i α x)=
      modelValue P (Real.log M) α (x/Real.log M)/(Real.log M:ℂ) := by
  let m := Real.log M
  let u := x/m
  have nz : (m:ℂ)≠0 := Complex.ofReal_ne_zero.mpr mp.ne'
  have n0 : P.natDegree≠0 := by
    intro e
    have f := Polynomial.eq_C_of_natDegree_eq_zero e
    have p := congrArg (Polynomial.eval 1) f
    simp only [Polynomial.eval_C,p₁,P.coeff_zero_eq_eval_zero,p₀] at p
    norm_num at p
  have pz := P.coeff_zero_eq_eval_zero.trans p₀
  have pv : (Complex.ofReal (P.eval u))=∑ i ∈ Finset.range P.natDegree, (P.coeff (i+1):ℂ)*(u:ℂ)^(i+1) := by
    rw [Polynomial.eval_eq_sum_range,Finset.sum_range_succ',pz]; simp [Complex.ofReal_sum]
  have dv : (Complex.ofReal (P.derivative.eval u))=∑ i ∈ Finset.range P.natDegree, (P.coeff (i+1):ℂ)*(i+1)*(u:ℂ)^i := by
    rw [Polynomial.eval_eq_sum_range' (Polynomial.natDegree_derivative_lt n0),Complex.ofReal_sum]
    simp [Polynomial.coeff_derivative]
  change _=((Complex.ofReal (P.derivative.eval u))+α*(m:ℂ)*(Complex.ofReal (P.eval u)))/(m:ℂ)
  rw [pv,dv,Finset.mul_sum,←Finset.sum_add_distrib,Finset.sum_div]
  apply Finset.sum_congr rfl; intro i _
  dsimp only [degreeWeight,residueMonomial,u]
  rw [Complex.ofReal_div,div_pow,div_pow]
  change (P.coeff (i+1):ℂ)/(m:ℂ)^(i+1)*_=_
  rw [pow_succ (m:ℂ)]; field_simp; ring

def polynomialProjection (P : Polynomial ℝ) (M : ℝ) (α β : ℂ) :=
  ∑ i ∈ Finset.range P.natDegree, ∑ j ∈ Finset.range P.natDegree, degreeWeight P M i*degreeWeight P M j*
    projectLines M (1/16) i j (residueAt (1/2+α) (1/2+β) (1/16))

private def samplePair (P : Polynomial ℝ) (M : ℝ) (α β : ℂ) :=
  ∑ n ∈ Finset.range ⌊M⌋₊, modelValue P (Real.log M) α (Real.log (M/(n+1))/Real.log M)*
    modelValue P (Real.log M) β (Real.log (M/(n+1))/Real.log M)/((n:ℂ)+1)

private theorem polynomial_main_sum (P : Polynomial ℝ) (p₀ : P.eval 0=0) (p₁ : P.eval 1=1)
    {M : ℝ} (mp : 0<Real.log M) (α β : ℂ) :
    (∑ i ∈ Finset.range P.natDegree, ∑ j ∈ Finset.range P.natDegree, degreeWeight P M i*degreeWeight P M j*
      (riemannZeta (1+(α+β))*(∑ n ∈ Finset.range ⌊M⌋₊, residueMonomial i α (Real.log (M/(n+1)))*
        residueMonomial j β (Real.log (M/(n+1)))/((n:ℂ)+1)))) =
      riemannZeta (1+(α+β))/(Real.log M:ℂ)^2*samplePair P M α β := by
  let m := Real.log M
  let Z := riemannZeta (1+(α+β))
  let S := Finset.range P.natDegree
  let N := Finset.range ⌊M⌋₊
  let x := fun n : ℕ ↦ Real.log (M/(n+1))
  let c := degreeWeight P M
  let f := fun i n ↦ c i*residueMonomial i α (x n)
  let g := fun j n ↦ c j*residueMonomial j β (x n)
  have expand (i j) : c i*c j*(Z*∑ n ∈ N, residueMonomial i α (x n)*residueMonomial j β (x n)/((n:ℂ)+1)) =
      ∑ n ∈ N, (Z/((n:ℂ)+1))*(f i n*g j n) := by
    simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro n _; dsimp [f,g]; ring
  change (∑ i ∈ S, ∑ j ∈ S, c i*c j*(Z*∑ n ∈ N, residueMonomial i α (x n)*residueMonomial j β (x n)/((n:ℂ)+1)))=_
  simp_rw [expand]
  have swap (i) := Finset.sum_comm (s:=S) (t:=N) (f:=fun j n ↦ Z/((n:ℂ)+1)*(f i n*g j n))
  simp_rw [swap]; rw [Finset.sum_comm]
  unfold samplePair; rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n _
  have e : (∑ i ∈ S, ∑ j ∈ S, Z/((n:ℂ)+1)*(f i n*g j n))=
      (Z/((n:ℂ)+1))*((∑ i ∈ S, f i n)*(∑ j ∈ S, g j n)) := by
    simp only [Finset.sum_mul,Finset.mul_sum]; rw [Finset.sum_comm]
  rw [e,residue_degree_sum P p₀ p₁ mp (x n) α,residue_degree_sum P p₀ p₁ mp (x n) β]
  dsimp only [x,Z]; ring

theorem polynomial_projection_sample (P : Polynomial ℝ) (p₀ : P.eval 0=0) (p₁ : P.eval 1=1)
    {K : ℝ} (kp : 0<K) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ M : ℝ in atTop, ∀ α β : ℂ, ‖α‖≤K/Real.log M → ‖β‖≤K/Real.log M →
    ‖polynomialProjection P M α β-riemannZeta (1+(α+β))/(Real.log M:ℂ)^2*samplePair P M α β‖ ≤
      C*‖riemannZeta (1+(α+β))‖/(Real.log M)^2 := by
  choose C bound using double_residue_projection kp
  let S := Finset.range P.natDegree
  let k := fun i j ↦ |P.coeff (i+1)| * |P.coeff (j+1)| * |C i j|
  refine ⟨∑ i ∈ S, ∑ j ∈ S, k i j,Finset.sum_nonneg (fun i _ ↦ Finset.sum_nonneg (fun j _ ↦ by dsimp [k]; positivity)),?_⟩
  have bd := (eventually_all_finset S).mpr fun i _ ↦ (eventually_all_finset S).mpr fun j _ ↦ bound i j
  filter_upwards [bd,Real.tendsto_log_atTop.eventually_gt_atTop 0] with M bd mp
  intro α β ha hb
  let m := Real.log M
  let Z := riemannZeta (1+(α+β))
  let c := degreeWeight P M
  let F := fun i j ↦ projectLines M (1/16) i j (residueAt (1/2+α) (1/2+β) (1/16))
  let G := fun i j ↦ Z*(∑ n ∈ Finset.range ⌊M⌋₊, residueMonomial i α (Real.log (M/(n+1)))*residueMonomial j β (Real.log (M/(n+1)))/((n:ℂ)+1))
  rw [←polynomial_main_sum P p₀ p₁ mp α β]
  change ‖(∑ i ∈ S, ∑ j ∈ S, c i*c j*F i j)-(∑ i ∈ S, ∑ j ∈ S, c i*c j*G i j)‖≤_
  rw [←Finset.sum_sub_distrib]; simp_rw [←Finset.sum_sub_distrib,←mul_sub]
  have hn (i) : ‖c i‖=|P.coeff (i+1)| /m^(i+1) := by simp [c,degreeWeight,m,abs_of_pos mp]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, k i j*‖Z‖/m^2 := Finset.sum_le_sum fun i hi ↦ (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj ↦ by
      rw [norm_mul,norm_mul,hn,hn]
      have est := mul_le_mul_of_nonneg_left (bd i hi j hj α β ha hb)
        (by positivity : 0≤(|P.coeff (i+1)| /m^(i+1))*(|P.coeff (j+1)| /m^(j+1)))
      apply est.trans
      have mp' : 0 < m := mp
      have b := le_abs_self (C i j)
      change _*(‖Z‖*(C i j*m^(i+j)))≤_
      rw [pow_add m i j,pow_succ m i,pow_succ m j]; dsimp only [k]
      have f : 0≤‖Z‖ * |P.coeff (i+1)| * |P.coeff (j+1)| / m^2 := by positivity
      convert mul_le_mul_of_nonneg_right b f using 1 <;> field_simp)
    _ = _  := by simp only [Finset.sum_div,Finset.sum_mul]; rfl

private def evalMass (M : ℝ) (P : Polynomial ℝ) : ℂ :=
  ∑ n ∈ Finset.range ⌊M⌋₊, Complex.ofReal (P.eval (Real.log (M/(n+1))/Real.log M))/((n:ℂ)+1)
private def integralMass (P : Polynomial ℝ) : ℂ := ∫ u : ℝ in 0..1, Complex.ofReal (P.eval u)
private def coeffMass (P : Polynomial ℝ) := ∑ i ∈ Finset.range (P.natDegree+1), |P.coeff i|

private theorem evalMass_error (P : Polynomial ℝ) {M : ℝ} (hm : 1≤M) (ml : 1<Real.log M) :
    ‖evalMass M P-(Real.log M:ℂ)*integralMass P‖≤coeffMass P := by
  have eq : evalMass M P= Complex.ofReal (∑ n ∈ Finset.range ⌊M⌋₊, P.eval (Real.log (M/(n+1))/Real.log M)/((n:ℝ)+1)) := by
    simp [evalMass,Complex.ofReal_sum]
  rw [eq,integralMass,intervalIntegral.integral_ofReal,←Complex.ofReal_mul,←Complex.ofReal_sub,Complex.norm_real]
  exact log_quadrature P hm ml

private theorem pair_expand (P : Polynomial ℝ) (m : ℝ) (α β : ℂ) (u : ℝ) :
    modelValue P m α u*modelValue P m β u=
      Complex.ofReal ((P.derivative^2).eval u)+((α+β)*m)*Complex.ofReal ((P*P.derivative).eval u)+
        ((α*m)*(β*m))*Complex.ofReal ((P^2).eval u) := by
  simp [modelValue]; ring

private theorem sample_pair_expand (P : Polynomial ℝ) (M : ℝ) (α β : ℂ) :
    samplePair P M α β= evalMass M (P.derivative^2)+((α+β)*Real.log M)*evalMass M (P*P.derivative)+
      ((α*Real.log M)*(β*Real.log M))*evalMass M (P^2) := by
  unfold samplePair evalMass
  simp only [Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro n _
  rw [pair_expand]; ring

private theorem int_pair_expand (P : Polynomial ℝ) (m : ℝ) (α β : ℂ) :
    residuePolynomial P m α β= integralMass (P.derivative^2)+((α+β)*m)*integralMass (P*P.derivative)+
      ((α*m)*(β*m))*integralMass (P^2) := by
  rw [residuePolynomial_expand]
  simp only [integralMass,Polynomial.eval_pow,Polynomial.eval_mul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

private theorem sample_pair_error (P : Polynomial ℝ) {K : ℝ} (kp : 0<K) :
    ∃ C : ℝ, 0≤C ∧ ∀ {M : ℝ}, 1≤M → 1<Real.log M → ∀ α β : ℂ, ‖α‖≤K/Real.log M → ‖β‖≤K/Real.log M →
    ‖samplePair P M α β-(Real.log M:ℂ)*residuePolynomial P (Real.log M) α β‖≤C := by
  let A := P.derivative^2
  let B := P*P.derivative
  let D := P^2
  have pos (F : Polynomial ℝ) : 0≤coeffMass F := Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _)
  have a0 := pos A
  have b0 := pos B
  have d0 := pos D
  refine ⟨coeffMass A+2*K*coeffMass B+K^2*coeffMass D,by positivity,?_⟩
  intro M M1 ml α β ha hb
  let m := Real.log M
  have mp : 0 < m := by linarith only [ml]
  let e := fun F ↦ evalMass M F-(m:ℂ)*integralMass F
  let s := (α+β)*(m:ℂ)
  let p := (α*(m:ℂ))*(β*(m:ℂ))
  have eq : samplePair P M α β-(m:ℂ)*residuePolynomial P m α β=e A+s*e B+p*e D := by
    rw [sample_pair_expand,int_pair_expand]; dsimp only [A,B,D,e,s,p,m]; ring
  have small (z : ℂ) (v : ‖z‖≤K/m) : ‖z*(m:ℂ)‖≤K := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp]; exact (le_div_iff₀ mp).mp v
  have ss : ‖s‖≤2*K := by dsimp [s]; rw [add_mul]; exact (norm_add_le ..).trans (by linarith only [small α ha,small β hb])
  have pp : ‖p‖≤K^2 := by dsimp [p]; rw [norm_mul,pow_two]; exact mul_le_mul (small α ha) (small β hb) (norm_nonneg _) kp.le
  rw [eq]
  exact (norm_add_le ..).trans (add_le_add ((norm_add_le ..).trans (add_le_add (evalMass_error A M1 ml)
    ((norm_mul ..).le.trans (mul_le_mul ss (evalMass_error B M1 ml) (norm_nonneg _) (by positivity)))))
    ((norm_mul ..).le.trans (mul_le_mul pp (evalMass_error D M1 ml) (norm_nonneg _) (by positivity))))

private theorem residue_uniform (P : Polynomial ℝ) {K : ℝ} (kp : 0<K) :
    ∃ C : ℝ, 0≤C ∧ ∀ {m : ℝ}, 0 < m → ∀ α β : ℂ, ‖α‖≤K/m → ‖β‖≤K/m →
    ‖residuePolynomial P m α β‖≤C := by
  refine ⟨‖integralMass (P.derivative^2)‖+2*K*‖integralMass (P*P.derivative)‖+K^2*‖integralMass (P^2)‖,by positivity,?_⟩
  intro m mp α β ha hb
  have small (z : ℂ) (v : ‖z‖≤K/m) : ‖z*(m:ℂ)‖≤K := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp]; exact (le_div_iff₀ mp).mp v
  have ss : ‖(α+β)*(m:ℂ)‖≤2*K := by rw [add_mul]; exact (norm_add_le ..).trans (by linarith only [small α ha,small β hb])
  have pp : ‖(α*(m:ℂ))*(β*(m:ℂ))‖≤K^2 := by rw [norm_mul,pow_two]; exact mul_le_mul (small α ha) (small β hb) (norm_nonneg _) kp.le
  rw [int_pair_expand]
  apply (norm_add_le ..).trans; apply add_le_add
  · apply (norm_add_le ..).trans; apply add_le_add le_rfl; rw [norm_mul]
    exact mul_le_mul_of_nonneg_right ss (norm_nonneg _)
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_right pp (norm_nonneg _)

private theorem zeta_laurent_bound : ∃ B r : ℝ, 0<B ∧ 0<r ∧ ∀ q : ℂ, q≠0 → ‖q‖<r →
    ‖riemannZeta (1+q)-q⁻¹‖≤B := by
  have h := (differentiable_riemannZeta₁.differentiableAt (x:=1)).isBigO_sub
  obtain ⟨B,bp,bd⟩ := h.exists_pos
  obtain ⟨r,rp,ball⟩ := Metric.eventually_nhds_iff.mp bd.bound
  refine ⟨B,r,bp,rp,?_⟩
  intro q qn qr
  have v := ball (y:=1+q) (by rwa [dist_eq_norm,add_sub_cancel_left])
  simp only [riemannZeta₁_one,add_sub_cancel_left] at v
  rw [riemannZeta_eq_inv_sub_mul (by simpa using qn : 1+q≠1),add_sub_cancel_left,
    show q⁻¹*riemannZeta₁ (1+q)-q⁻¹=(riemannZeta₁ (1+q)-1)/q by ring,norm_div]
  exact (div_le_iff₀ (norm_pos_iff.mpr qn)).mpr v

/-- The separated main residue with the full fixed mollifier polynomial. -/
theorem polynomial_projection_main (P : Polynomial ℝ) (p₀ : P.eval 0=0) (p₁ : P.eval 1=1)
    {K : ℝ} (kp : 0<K) : ∃ C : ℝ, 0≤C ∧ ∀ᶠ M : ℝ in atTop, ∀ α β : ℂ,
    ‖α‖≤K/Real.log M → ‖β‖≤K/Real.log M → 1/(K*Real.log M)≤‖α+β‖ →
    ‖polynomialProjection P M α β-residuePolynomial P (Real.log M) α β/((α+β)*Real.log M)‖ ≤ C/Real.log M := by
  obtain ⟨A,ap,proj⟩ := polynomial_projection_sample P p₀ p₁ kp
  obtain ⟨D,dp,sample⟩ := sample_pair_error P kp
  obtain ⟨B,r,bp,rp,zbd⟩ := zeta_laurent_bound
  obtain ⟨E,ep,reg⟩ := residue_uniform P kp
  refine ⟨(A+D)*(B+K)+B*E,by positivity,?_⟩
  filter_upwards [proj,eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop (max 1 (2*K/r))] with M proj M2 lg
  intro α β ha hb hq
  let m := Real.log M
  let q := α+β
  let Z := riemannZeta (1+q)
  let V := residuePolynomial P m α β
  let U := samplePair P M α β
  let F := polynomialProjection P M α β
  have m1 : 1 < m := (le_max_left ..).trans_lt lg
  have mp : 0 < m := by linarith only [m1]
  have nz : (m:ℂ)≠0 := Complex.ofReal_ne_zero.mpr mp.ne'
  have q0 : 0<‖q‖ := (by positivity : 0<1/(K*m)).trans_le hq
  have qr : ‖q‖<r := (norm_add_le ..).trans_lt (by
    have e := (div_lt_iff₀ rp).mp ((le_max_right ..).trans_lt lg)
    have f : 2*(K/m)<r := by rw [←mul_div_assoc,div_lt_iff₀ mp]; linarith only [e]
    linarith only [f,ha,hb])
  have z := zbd q (norm_pos_iff.mp q0) qr
  have qi : ‖q⁻¹‖≤K*m := by rw [norm_inv,←one_div,div_le_iff₀ q0]; linarith only [(div_le_iff₀ (mul_pos kp mp)).mp hq]
  have zn : ‖Z‖≤(B+K)*m := (norm_le_norm_sub_add _ q⁻¹).trans (by
    linarith only [z,qi,mul_le_mul_of_nonneg_left m1.le bp.le])
  have a := proj α β ha hb
  have b := sample (by linarith) m1 α β ha hb
  have c := reg mp α β ha hb
  have mid : ‖Z/(m:ℂ)^2*(U-(m:ℂ)*V)‖≤(B+K)*D/m := by
    rw [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp]
    have v := mul_le_mul (div_le_div_of_nonneg_right zn (sq_nonneg m)) b (norm_nonneg _) (by positivity)
    apply v.trans_eq; field_simp
  have endErr : ‖(Z-q⁻¹)*V/(m:ℂ)‖≤B*E/m := by
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp]
    exact div_le_div_of_nonneg_right (mul_le_mul z c (norm_nonneg _) bp.le) mp.le
  have start : ‖F-Z/(m:ℂ)^2*U‖≤A*(B+K)/m := by
    apply a.trans
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left zn ap) (sq_nonneg m)).trans_eq
    field_simp
  have eq : F-V/(q*(m:ℂ))=(F-Z/(m:ℂ)^2*U)+Z/(m:ℂ)^2*(U-(m:ℂ)*V)+(Z-q⁻¹)*V/(m:ℂ) := by
    field_simp; ring
  change ‖F-V/(q*(m:ℂ))‖≤_
  rw [eq]; apply (norm_add_le ..).trans
  apply (add_le_add ((norm_add_le ..).trans (add_le_add start mid)) endErr).trans_eq
  dsimp only [m]; ring



private def branchShift (dual : Bool) (α β : ℂ) := if dual then -β else α
private def branchWeight (dual : Bool) (α β : ℂ) (w : ℝ → ℂ) (t : ℝ) :=
  if dual then w t*dualAt α β t else w t

private def pairSum (S : Finset ℕ) (c d : ℕ → ℂ) (B : ℕ → ℕ → ℂ) :=
  ∑ h ∈ S, ∑ k ∈ S, c h*d k*B h k

private def degreeSum (P : Polynomial ℝ) (M : ℝ) :=
  pairSum (Finset.range P.natDegree) (degreeWeight P M) (degreeWeight P M)

private theorem pairSum_transpose (P : Polynomial ℝ) (p₀ : P.eval 0=0) {M : ℝ} (mp : 0<M)
    (F : ℕ → ℕ → ℂ) :
    pairSum (mollifierSupport M) (fun h ↦ (mollifierCoeff P M h:ℂ)) (fun k ↦ (mollifierCoeff P M k:ℂ)) F =
    degreeSum P M (fun i j ↦ pairSum (mollifierSupport M) (cutCoeff M j) (cutCoeff M i) F) := by
  let S := mollifierSupport M
  let D := Finset.range P.natDegree
  let f := fun i j h k ↦ degreeWeight P M i*degreeWeight P M j*(cutCoeff M j h*cutCoeff M i k*F h k)
  have one h (hh : h∈S) k (hk : k∈S) : (mollifierCoeff P M h:ℂ)*(mollifierCoeff P M k:ℂ)*F h k =
      ∑ i ∈ D, ∑ j ∈ D, f i j h k := by
    rw [mollifierCoeff_expand mp P p₀ hh,mollifierCoeff_expand mp P p₀ hk]
    simp only [Finset.sum_mul,Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; dsimp only [f]; ring
  have swap (s r q : Finset ℕ) (g : ℕ → ℕ → ℕ → ℂ) :
      (∑ a ∈ s, ∑ b ∈ r, ∑ c ∈ q, g a b c) = ∑ b ∈ r, ∑ c ∈ q, ∑ a ∈ s, g a b c := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro b _; rw [Finset.sum_comm]
  unfold pairSum degreeSum
  change (∑ h ∈ S, ∑ k ∈ S, _)=_
  calc
    _ = ∑ h ∈ S, ∑ k ∈ S, ∑ i ∈ D, ∑ j ∈ D, f i j h k :=
      Finset.sum_congr rfl fun h hh ↦ Finset.sum_congr rfl fun k hk ↦ one h hh k hk
    _ = ∑ i ∈ D, ∑ j ∈ D, ∑ h ∈ S, ∑ k ∈ S, f i j h k := by
      simp_rw [swap S D D (fun k i j ↦ f i j _ k)]
      exact swap S D D _
    _ = _ := by simp only [pairSum,Finset.mul_sum,f,S,D]

set_option maxHeartbeats 800000 in
private theorem branchWeight_cont {a b : ℂ} (ba : BaseShifts a b (1-a-b)) :
    Continuous (fun t : ℝ ↦ dualRatio (a+t*I) (b-t*I)) := by
  have g (f : ℝ → ℂ) (fc : Continuous f) (fp : ∀ t, 0<(f t).re) : Continuous (fun t ↦ Gammaℝ (f t)) :=
    continuous_iff_continuousAt.mpr fun t ↦ (gammaR_regular (fp t)).continuousAt.comp (fc.continuousAt)
  have c₁ := g (fun t ↦ 1-(b+t*(-I))) (by fun_prop) (by intro t; simp; linarith [ba.bh])
  have c₂ := g (fun t ↦ 1-(a+t*I)) (by fun_prop) (by intro t; simp; linarith [ba.ah])
  have c₃ := g (fun t ↦ a+t*I) (by fun_prop) (by intro t; simp; linarith [ba.al])
  have c₄ := g (fun t ↦ b-t*I) (by fun_prop) (by intro t; simp; linarith [ba.bl])
  simp only [mul_neg,←sub_eq_add_neg] at c₁
  exact (c₁.mul c₂).div (c₃.mul c₄) (fun t ↦ pair_ne (a:=a+t*I) (b:=b-t*I) (by simp; linarith [ba.al]) (by simp; linarith [ba.bl]))

set_option maxHeartbeats 1000000 in
private theorem branch_split (dual : Bool) (i j : ℕ) {X θ W : ℝ} {α β : ℂ} {w : ℝ → ℂ} {J : ℕ}
    (big : 32≤X) (win : Window X W J w) (W0 : 0≤W)
    (ba : BaseShifts (1/2+α) (1/2+β) (1-(1/2+α)-(1/2+β))) (qp : 0<‖α+β‖) :
    let M := X^θ
    let U := branchShift dual α β
    let V := branchShift dual β α
    let v := branchWeight dual α β w
    pairSum (mollifierSupport M) (cutCoeff M j) (cutCoeff M i) (fun h k ↦ diagonalPart dual (1/2+α) (1/2+β) h k w)=
      (∫ t, v t)*projectLines M (1/16) i j (residueAt (1/2+U) (1/2+V) (1/16))+logDiagonalRemainder θ X U V v i j := by
  intro M U V v
  let a : ℂ := 1/2+α
  let b : ℂ := 1/2+β
  let S := mollifierSupport M
  let F := fun h k t ↦ w t*(if dual then dualRatio (a+t*I) (b-t*I)*diagonalFiber (1-b) (1-a) h k t else diagonalFiber a b h k t)
  let D := fun t ↦ logDiagonal M (1/2+U) (1/2+V) t i j
  let Z := projectLines M (1/16) i j (residueAt (1/2+U) (1/2+V) (1/16))
  have xp : 0<X := by linarith
  have mp : 0<M := Real.rpow_pos_of_pos xp _
  have ab : a+b-1=α+β := by dsimp [a,b]; ring
  have abp : 0<‖a+b-1‖ := ab ▸ qp
  have e₁ : 1/2+(-β)=1-b := by dsimp [b]; ring
  have e₂ : 1/2+(-α)=1-a := by dsimp [a]; ring
  have ns : ‖(1/2+U)+(1/2+V)-1‖=‖α+β‖ := by
    cases dual
    · change ‖a+b-1‖=_; rw [ab]
    · change ‖1/2+(-β)+(1/2+(-α))-1‖=_; rw [show (1/2:ℂ)+(-β)+(1/2+(-α))-1= -(α+β) by ring,norm_neg]
  have ap : 0<(1/2+U).re ∧ 0<(1/2+V).re := by
    have h := ba.al; have h' := ba.bl; have l := ba.ah; have l' := ba.bh
    cases dual <;> dsimp [U,V,branchShift] <;> simp at * <;> constructor <;> linarith
  have q1 : ‖α+β‖≤1 := by
    have h := ba.nc; rw [show 1-(1/2+α)-(1/2+β)= -(α+β) by ring,norm_neg] at h; linarith
  have ident (t) : v t*D t=∑ h ∈ S, ∑ k ∈ S, (cutCoeff M j h*cutCoeff M i k)*F h k t := by
    dsimp only [D]; rw [log_diagonal_fibers mp i j ap.1 ap.2 (ns ▸ qp) (ns ▸ q1)]
    simp only [Finset.mul_sum]; apply Finset.sum_congr rfl; intro h _
    apply Finset.sum_congr rfl; intro k _
    cases dual
    · change w t*(cutCoeff M j h*cutCoeff M i k*diagonalFiber a b h k t)=_; dsimp [F]; ring
    · change (w t*dualRatio (a+t*I) (b-t*I))*(cutCoeff M j h*cutCoeff M i k*diagonalFiber (1/2+(-β)) (1/2+(-α)) h k t)=_
      rw [e₁,e₂]; dsimp [F]; ring
  have integrableF (h k) : Integrable (F h k) := (diagonal_fiber_exchange dual big win W0 ba (h:=h) (k:=k) abp).1
  have iD : Integrable (fun t ↦ v t*D t) := by
    simp_rw [ident]; exact integrable_finsetSum _ fun h _ ↦ integrable_finsetSum _ fun k _ ↦ (integrableF h k).const_mul _
  have supp (t) (ht : t∉Icc (X/4) (2*X)) : v t=0 := by
    have z : w t=0 := Function.notMem_support.mp fun hs ↦ ht (win.supported hs)
    cases dual <;> simp [v,branchWeight,z]
  have cv : Continuous v := by
    cases dual
    · exact win.smooth.continuous
    · exact win.smooth.continuous.mul (branchWeight_cont ba)
  have iv : Integrable v := cv.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc (fun t ht ↦ by by_contra ho; exact ht (supp t ho)))
  have err : logDiagonalRemainder θ X U V v i j=(∫ t, v t*D t)-(∫ t, v t)*Z := by
    unfold logDiagonalRemainder
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht ↦ by rw [supp t ht,zero_mul])]
    change (∫ t,v t*(D t-Z))=_
    simp_rw [mul_sub]; rw [integral_sub iD (iv.mul_const _),MeasureTheory.integral_mul_const]
  rw [err]; change _=(∫ t,v t)*Z+((∫ t,v t*D t)-(∫ t,v t)*Z)
  rw [add_sub_cancel]
  have orig := finite_diagonal_integral dual mp i j big win W0 ba abp
  apply orig.trans; apply MeasureTheory.integral_congr_ae; filter_upwards with t
  cases dual
  · rfl
  · change w t*(dualRatio (a+t*I) (b-t*I)*logDiagonal M (1-b) (1-a) t i j)=
        w t*dualRatio (a+t*I) (b-t*I)*logDiagonal M (1/2+(-β)) (1/2+(-α)) t i j
    rw [e₁,e₂,mul_assoc]

private theorem coeff_bounded (P : Polynomial ℝ) : ∃ B : ℝ, 0≤B ∧ ∀ {M : ℝ}, 1<M →
    ∀ n∈mollifierSupport M, ‖(mollifierCoeff P M n:ℂ)‖≤B := by
  obtain ⟨u,_,p⟩ := isCompact_Icc.exists_isMaxOn (show (Icc (0:ℝ) 1).Nonempty from ⟨0,by simp⟩) P.continuous.abs.continuousOn
  refine ⟨|P.eval u|,abs_nonneg _,?_⟩
  intro M M1 n hn
  have np : 1≤n := (Finset.mem_Icc.mp hn).1
  have nr : (1:ℝ)≤n := by exact_mod_cast np
  have n0 : 0<(n:ℝ) := by linarith
  have nm : (n:ℝ)≤M := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
  have yp : Real.log (M/n)/Real.log M ∈ Icc (0:ℝ) 1 := ⟨div_nonneg (Real.log_nonneg ((one_le_div n0).mpr nm)) (Real.log_pos M1).le,
    (div_le_one (Real.log_pos M1)).mpr (Real.log_le_log (by positivity) (div_le_self (by linarith) nr))⟩
  have mu : |(ArithmeticFunction.moebius n:ℝ)|≤1 := by exact_mod_cast @ArithmeticFunction.abs_moebius_le_one n
  have root : 1≤(n:ℝ)^(1/2:ℝ) := Real.one_le_rpow nr (by norm_num)
  rw [Complex.norm_real,Real.norm_eq_abs,mollifierCoeff,abs_div,abs_mul,abs_of_nonneg (by linarith only [root] : 0≤(n:ℝ)^(1/2:ℝ))]
  exact (div_le_self (by positivity) root).trans ((mul_le_of_le_one_left (abs_nonneg _) mu).trans (p yp))

private def branchSum (dual : Bool) (P : Polynomial ℝ) (M : ℝ) (α β : ℂ) (w : ℝ → ℂ) :=
  pairSum (mollifierSupport M) (fun h ↦ (mollifierCoeff P M h:ℂ)) (fun k ↦ (mollifierCoeff P M k:ℂ))
    (fun h k ↦ diagonalPart dual (1/2+α) (1/2+β) h k w)

private theorem moment_branch_error (P : Polynomial ℝ) {θ : ℝ} (tp : 0<θ) (th : θ<1/2) :
    ∃ J : ℕ, ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ {W : ℝ} {w : ℝ → ℂ}, Window X W J w → 0≤W →
    ∀ R : ℝ, ∀ α β : ℂ, BaseShifts (1/2+α) (1/2+β) (1-(1/2+α)-(1/2+β)) → 12/X≤‖α+β‖ →
    ‖youngMoment X R θ P w α β-branchSum false P (X^θ) α β w-branchSum true P (X^θ) α β w‖≤C*W := by
  obtain ⟨J,K,k0,twist⟩ := twisted_diagonal th 2
  obtain ⟨B,b0,data⟩ := coeff_bounded P
  refine ⟨J,B^2*K,by positivity,?_⟩
  filter_upwards [twist,eventually_ge_atTop (32:ℝ)] with X twist big
  intro W w win W0 R α β ba sep
  let M := X^θ
  let S := mollifierSupport M
  let c := fun h ↦ (mollifierCoeff P M h:ℂ)
  let a : ℂ := 1/2+α
  let b : ℂ := 1/2+β
  let Z := fun h k ↦ ∫ t,zetaWave a b h k w t
  let F := fun d h k ↦ diagonalPart d a b h k w
  have X1 : 1<X := by linarith
  have X0 : 0<X := by linarith
  have M1 : 1<M := Real.one_lt_rpow X1 tp
  have MX : M≤X := by simpa using Real.rpow_le_rpow_of_exponent_le X1.le (by linarith only [th] : θ≤1)
  have length {n : ℕ} (hn : n∈S) : (n:ℝ)≤M := (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith))
  have len h (hh : h∈S) k (hk : k∈S) : (h:ℝ)*k≤X^(2*θ) := by
    rw [two_mul,Real.rpow_add X0]; exact mul_le_mul (length hh) (length hk) (Nat.cast_nonneg _) (by linarith only [M1])
  have ar : α.re<1/2 := by have := ba.ah; simp at this; linarith
  have br : β.re<1/2 := by have := ba.bh; simp at this; linarith
  have q := show a+b-1=α+β by dsimp [a,b]; ring
  have err h (hh : h∈S) k (hk : k∈S) : ‖Z h k-F false h k-F true h k‖≤K*W/X^2 :=
    twist win W0 ba (q ▸ sep) (Finset.mem_Icc.mp hh).1 (Finset.mem_Icc.mp hk).1 (len h hh k hk)
  have nc : (S.card:ℝ)≤X := by
    simp only [S,mollifierSupport,Nat.card_Icc,Nat.add_sub_cancel]
    exact (Nat.floor_le (by linarith : 0≤M)).trans MX
  rw [moment_twisted_integrals X0 win R θ P α β ar br]
  change ‖(∑ h ∈ S, ∑ k ∈ S, c h*c k*Z h k)-(∑ h ∈ S, ∑ k ∈ S, c h*c k*F false h k)-
      (∑ h ∈ S, ∑ k ∈ S, c h*c k*F true h k)‖≤_
  simp_rw [←Finset.sum_sub_distrib,←mul_sub]
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ h ∈ S, ∑ k ∈ S, B^2*(K*W/X^2) := Finset.sum_le_sum fun h hh ↦ (norm_sum_le ..).trans (Finset.sum_le_sum fun k hk ↦ by
      rw [norm_mul,norm_mul,pow_two]
      exact mul_le_mul (mul_le_mul (data M1 h hh) (data M1 k hk) (norm_nonneg _) b0) (err h hh k hk) (norm_nonneg _) (by positivity))
    _ = (S.card:ℝ)^2*(B^2*(K*W/X^2)) := by simp; ring
    _ ≤ X^2*(B^2*(K*W/X^2)) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) nc 2) (by positivity)
    _ = _ := by field_simp

private theorem branch_projection (dual : Bool) (P : Polynomial ℝ) (p₀ : P.eval 0=0)
    {θ K : ℝ} (tp : 0<θ) (th : θ<1/2) (kp : 0<K) :
    ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ {J : ℕ} {W : ℝ} {w : ℝ → ℂ}, Window X W J w → 0≤W →
    (∀ t∈Icc (X/4) (2*X), ‖w t‖≤1) → ∀ α β : ℂ, ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X →
    1/(K*Real.log X)≤‖α+β‖ → BaseShifts (1/2+α) (1/2+β) (1-(1/2+α)-(1/2+β)) →
    ‖branchSum dual P (X^θ) α β w-(∫ t, branchWeight dual α β w t)*
      polynomialProjection P (X^θ) (branchShift dual α β) (branchShift dual β α)‖≤C*X^(1-(1-2*θ)/64) := by
  let d := (1-2*θ)/64
  let S := Finset.range P.natDegree
  have one (i j : ℕ) : ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ (α β : ℂ) (w : ℝ → ℂ),
    ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X → 1/(K*Real.log X)≤‖α+β‖ → (∀ t∈Icc (X/4) (2*X), ‖w t‖≤1) →
    ‖logDiagonalRemainder θ X (branchShift dual α β) (branchShift dual β α) (branchWeight dual α β w) i j‖≤C*X^(1-d) := by
    cases dual
    · obtain ⟨_,C,cp,est⟩ := log_diagonal_residue_power tp th kp i j
      refine ⟨C,cp,?_⟩; filter_upwards [est] with X est
      intro α β w ha hb hq w1; change ‖logDiagonalRemainder θ X α β w i j‖≤_; simpa only [mul_one] using est α β w 1 ha hb hq zero_le_one w1
    · exact dual_log_diagonal_residue_power tp th kp i j
  choose C pos est using one
  let b := fun i j ↦ |P.coeff (i+1)| * |P.coeff (j+1)| * C i j
  refine ⟨∑ i ∈ S, ∑ j ∈ S, b i j,Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by dsimp only [b]; exact mul_nonneg (by positivity) (pos ..),?_⟩
  have all := (eventually_all_finset S).mpr fun i _ ↦ (eventually_all_finset S).mpr fun j _ ↦ est i j
  filter_upwards [all,eventually_ge_atTop (32:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (1/θ)] with X bd big lg
  intro J W w win W0 w1 α β ha hb hq ba
  let M := X^θ
  let a := branchShift dual α β
  let β' := branchShift dual β α
  let v := branchWeight dual α β w
  let L := ∫ t,v t
  let F := fun i j ↦ projectLines M (1/16) i j (residueAt (1/2+a) (1/2+β') (1/16))
  let E := fun i j ↦ logDiagonalRemainder θ X a β' v i j
  let c := degreeWeight P M
  have xp : 0<X := by linarith
  have qp : 0<‖α+β‖ := (by have : 0<Real.log X := Real.log_pos (by linarith); positivity : 0<1/(K*Real.log X)).trans_le hq
  have m1 : 1≤Real.log M := by rw [Real.log_rpow xp]; linarith only [(div_le_iff₀ tp).mp lg]
  have weight (i) : ‖c i‖≤|P.coeff (i+1)| := by
    dsimp only [c,degreeWeight]; rw [norm_div,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (by linarith : 0<Real.log M)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ m1)
  have ident : branchSum dual P M α β w-L*polynomialProjection P M a β'=degreeSum P M E := by
    rw [branchSum,pairSum_transpose P p₀ (Real.rpow_pos_of_pos xp θ)]
    dsimp only [degreeSum,pairSum,polynomialProjection]
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    have one := branch_split (θ:=θ) dual i j big win W0 ba qp
    change c i*c j*(_)-L*(c i*c j*F i j)=c i*c j*E i j
    change (∑ h ∈ mollifierSupport M, ∑ k ∈ mollifierSupport M, cutCoeff M j h*cutCoeff M i k*diagonalPart dual (1/2+α) (1/2+β) h k w)=L*F i j+E i j at one
    rw [one]; ring
  rw [ident]; change ‖∑ i ∈ S, ∑ j ∈ S, c i*c j*E i j‖≤_; apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, b i j*X^(1-d) := Finset.sum_le_sum fun i hi ↦ (norm_sum_le ..).trans (Finset.sum_le_sum fun j hj ↦ by
      rw [norm_mul,norm_mul]; dsimp only [b]; rw [mul_assoc (|P.coeff (i+1)| * |P.coeff (j+1)|)]
      exact mul_le_mul (mul_le_mul (weight i) (weight j) (norm_nonneg _) (abs_nonneg _)) (bd i hi j hj α β w ha hb hq w1) (norm_nonneg _) (by positivity))
    _ = _ := by simp only [Finset.sum_mul]; rfl

private theorem mass_bound {X B : ℝ} (xp : 0<X) {f : ℝ → ℂ}
    (out : ∀ t∉Icc (X/4) (2*X), f t=0) (bp : 0≤B)
    (bd : ∀ t∈Icc (X/4) (2*X), ‖f t‖≤B) : ‖∫ t,f t‖≤2*X*B := by
  rw [←setIntegral_eq_integral_of_forall_compl_eq_zero out]
  have h := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Icc (X/4) (2*X)) (C:=B)
    (measure_Icc_lt_top (μ:=volume)) bd
  apply h.trans
  rw [Real.volume_real_Icc,max_eq_left (by linarith)]
  nlinarith only [mul_nonneg xp.le bp]

private theorem dual_mass_estimates {K : ℝ} (kp : 0<K) :
    ∃ J C : ℝ, 0<J ∧ 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ α β : ℂ, ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X →
    ∀ {n : ℕ} {W : ℝ} {w : ℝ → ℂ}, Window X W n w → (∀ t∈Icc (X/4) (2*X), ‖w t‖≤1) →
    BaseShifts (1/2+α) (1/2+β) (1-(1/2+α)-(1/2+β)) →
    let mass := ∫ t,w t
    let v := ∫ t,w t*dualAt α β t
    ‖mass‖≤2*X ∧ ‖v‖≤2*X*J ∧ ‖v-Complex.exp (-(Real.log X:ℂ)*(α+β))*mass‖≤2*X*C/Real.log X := by
  obtain ⟨J,jp,bd⟩ := dual_block_bound kp
  obtain ⟨C,cp,appro⟩ := dual_ratio_shift kp
  refine ⟨J,C,jp,cp,?_⟩
  filter_upwards [bd,appro,eventually_ge_atTop (32:ℝ)] with X bd appro big
  intro α β ha hb n W w win amp ba mass v
  let e := Complex.exp (-(Real.log X:ℂ)*(α+β))
  have xp : 0<X := by linarith
  have lp : 0<Real.log X := Real.log_pos (by linarith)
  have out (t) (ht : t∉Icc (X/4) (2*X)) : w t=0 := Function.notMem_support.mp (fun hs ↦ ht (win.supported hs))
  have iw : Integrable w := win.smooth.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact isCompact_Icc win.supported)
  have cont : Continuous (fun t ↦ w t*dualAt α β t) := win.smooth.continuous.mul (branchWeight_cont ba)
  have iv : Integrable (fun t ↦ w t*dualAt α β t) := cont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun t ht ↦ by by_contra ho; exact ht (by change w t*dualAt α β t=0; rw [out t ho,zero_mul]))
  refine ⟨by simpa only [mul_one] using mass_bound xp out zero_le_one amp,
    mass_bound xp (fun t ht ↦ by rw [out t ht,zero_mul]) jp.le (fun t ht ↦ by rw [norm_mul]; simpa only [one_mul] using mul_le_mul (amp t ht) (bd ht ha hb) (norm_nonneg _) zero_le_one),?_⟩
  change ‖(∫ t,w t*dualAt α β t)-e*(∫ t,w t)‖≤_
  rw [←MeasureTheory.integral_const_mul,←integral_sub iv (iw.const_mul _)]
  apply (mass_bound (f:=fun t ↦ w t*dualAt α β t-e*w t) xp (fun t ht ↦ by simp [out t ht]) (by positivity : 0≤C/Real.log X) ?_).trans_eq
  · ring
  · intro t ht
    rw [mul_comm e (w t),←mul_sub,norm_mul]
    exact (mul_le_mul (amp t ht) (appro α β ha hb t ht) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem shift_base {α β : ℂ} (ha : ‖α‖≤1/16) (hb : ‖β‖≤1/16) :
    BaseShifts (1/2+α) (1/2+β) (1-(1/2+α)-(1/2+β)) := by
  have a := abs_le.mp ((abs_re_le_norm α).trans ha)
  have b := abs_le.mp ((abs_re_le_norm β).trans hb)
  have half : ‖(1/2:ℂ)‖=(1/2:ℝ) := by norm_num
  refine ⟨(norm_add_le ..).trans (by rw [half]; linarith),(norm_add_le ..).trans (by rw [half]; linarith),
    by simp; linarith,by simp; linarith,by simp; linarith,by simp; linarith,?_⟩
  rw [show 1-(1/2+α)-(1/2+β)= -(α+β) by ring,norm_neg]; exact (norm_add_le ..).trans (by linarith)

private theorem log_absorb {d : ℝ} (dp : 0<d) : ∀ᶠ X : ℝ in atTop, X^(1-d)≤X/Real.log X := by
  have bd := (isLittleO_log_rpow_rpow_atTop (s:=d) (1:ℝ) dp).bound zero_lt_one
  filter_upwards [bd,eventually_ge_atTop (2:ℝ)] with X bd big
  have xp : 0<X := by linarith
  have lp : 0<Real.log X := Real.log_pos (by linarith)
  simp only [Real.rpow_one,Real.norm_eq_abs,abs_of_pos lp,abs_of_pos (Real.rpow_pos_of_pos xp d),one_mul] at bd
  rw [Real.rpow_sub xp,Real.rpow_one,le_div_iff₀ lp,div_mul_eq_mul_div,div_le_iff₀ (Real.rpow_pos_of_pos xp d)]
  exact mul_le_mul_of_nonneg_left bd xp.le

private theorem six_errors (a b c d e f : ℂ) {A B C D E F : ℝ}
    (ha : ‖a‖≤A) (hb : ‖b‖≤B) (hc : ‖c‖≤C) (hd : ‖d‖≤D) (he : ‖e‖≤E) (hf : ‖f‖≤F) :
    ‖a+b+c+d+e+f‖≤A+B+C+D+E+F := by
  apply (norm_add_le ..).trans; apply add_le_add _ hf
  apply (norm_add_le ..).trans; apply add_le_add _ he
  apply (norm_add_le ..).trans; apply add_le_add _ hd
  apply (norm_add_le ..).trans; apply add_le_add _ hc
  exact (norm_add_le ..).trans (add_le_add ha hb)



/-- Uniform separated-shift formula, before applying holomorphy on the bidisc. -/
theorem young_shifted_separated (P : Polynomial ℝ) (p₀ : P.eval 0=0) (p₁ : P.eval 1=1)
    {θ K : ℝ} (tp : 0<θ) (th : θ<1/2) (kp : 0<K) :
    ∃ J : ℕ, ∀ W : ℝ, 0≤W → ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ {w : ℝ → ℂ}, Window X W J w →
    (∀ t∈Icc (X/4) (2*X), ‖w t‖≤1) → ∀ R : ℝ, ∀ α β : ℂ, ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X →
    1/(K*Real.log X)≤‖α+β‖ →
    ‖youngMoment X R θ P w α β-momentConstant P (Real.log X) (Real.log (X^θ)) α β*(∫ t,w t)‖≤C*X/Real.log X := by
  let H := max (θ*K) (K/θ)
  have hp : 0<H := lt_of_lt_of_le (mul_pos tp kp) (le_max_left ..)
  obtain ⟨j,A,ap,off⟩ := moment_branch_error P tp th
  refine ⟨j,?_⟩
  intro W W0
  obtain ⟨B,bp,main⟩ := branch_projection false P p₀ tp th kp
  obtain ⟨D,dp,dual⟩ := branch_projection true P p₀ tp th kp
  obtain ⟨U,up,proj⟩ := polynomial_projection_main P p₀ p₁ hp
  obtain ⟨V,vp,reg⟩ := residue_uniform P hp
  obtain ⟨J,F,jp,fp,masses⟩ := dual_mass_estimates kp
  let d := (1-2*θ)/64
  have d0 : 0<d := by dsimp [d]; linarith
  let C := A*W+B+D+2*U/θ+2*J*U/θ+2*F*(V*H)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have delta := Real.isLittleO_log_id_atTop.bound (show (0:ℝ)<1/(12*K) by positivity)
  filter_upwards [off,main,dual,(tendsto_rpow_atTop tp).eventually proj,masses,log_absorb d0,delta,
    eventually_ge_atTop (32:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (16*K)] with X off main dual proj mass powSaving delta big lg
  intro w win amp R α β ha hb sep
  let L := Real.log X
  let M := X^θ
  let m := Real.log M
  let q := α+β
  let T := X/L
  let z := ∫ t,w t
  let v := ∫ t,w t*dualAt α β t
  let e := Complex.exp (-(L:ℂ)*q)
  let a₀ := polynomialProjection P M α β
  let a₁ := polynomialProjection P M (-β) (-α)
  let r₀ := residuePolynomial P m α β/(q*(m:ℂ))
  let r₁ := residuePolynomial P m (-β) (-α)/((-q)*(m:ℂ))
  let b₀ := branchSum false P M α β w
  let b₁ := branchSum true P M α β w
  let y := youngMoment X R θ P w α β
  have xp : 0<X := by linarith
  have lp : 0<L := Real.log_pos (by linarith)
  have ml : m=θ*L := Real.log_rpow xp _
  have mp : 0 < m := ml ▸ mul_pos tp lp
  have qo : 0<‖q‖ := (by positivity : 0<1/(K*L)).trans_le sep
  have qn := norm_pos_iff.mp qo
  have base : BaseShifts (1/2+α) (1/2+β) (1-(1/2+α)-(1/2+β)) :=
    shift_base (ha.trans ((div_le_iff₀ lp).mpr (by linarith only [lg]))) (hb.trans ((div_le_iff₀ lp).mpr (by linarith only [lg])))
  have sep' : 12/X≤‖α+β‖ := by
    apply le_trans _ sep
    simp only [Real.norm_eq_abs,abs_of_pos (show 0<Real.log X from lp),abs_of_pos xp,id_eq] at delta
    apply (div_le_div_iff₀ xp (mul_pos kp lp)).mpr
    have h : L≤X/(12*K) := by simpa only [one_div_mul_eq_div] using delta
    linarith only [(le_div_iff₀ (by positivity : 0<12*K)).mp h]
  have sr : K/L≤H/m := by
    rw [div_le_div_iff₀ lp mp,ml]; nlinarith only [mul_le_mul_of_nonneg_right (le_max_left (θ*K) (K/θ)) lp.le]
  have sq : 1/(H*m)≤‖q‖ := by
    apply le_trans _ sep; apply one_div_le_one_div_of_le (mul_pos kp lp)
    rw [ml]; nlinarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ tp).mp (le_max_right (θ*K) (K/θ))) lp.le]
  have qa : ‖α‖≤H/m := ha.trans sr
  have qb : ‖β‖≤H/m := hb.trans sr
  have nq : -β + -α= -q := by dsimp [q]; ring
  have negA : ‖-β‖≤H/m := by rwa [norm_neg]
  have negB : ‖-α‖≤H/m := by rwa [norm_neg]
  have neQ : 1/(H*m)≤‖-β + -α‖ := by rwa [nq,norm_neg]
  have b₀e : ‖b₀-z*a₀‖≤B*T := (main win W0 amp α β ha hb sep base).trans (mul_le_mul_of_nonneg_left powSaving bp)
  have b₁e : ‖b₁-v*a₁‖≤D*T := (dual win W0 amp α β ha hb sep base).trans (mul_le_mul_of_nonneg_left powSaving dp)
  have p₀e : ‖a₀-r₀‖≤U/m := proj α β qa qb sq
  have p₁e : ‖a₁-r₁‖≤U/m := by simpa only [nq] using proj (-β) (-α) negA negB neQ
  obtain ⟨zle,vle,ve⟩ := mass α β ha hb win amp base
  have rb : ‖r₁‖≤V*H := by
    dsimp only [r₁]; rw [norm_div,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos mp,div_le_iff₀ (mul_pos qo mp)]
    apply (reg mp (-β) (-α) negA negB).trans
    have a := (div_le_iff₀ (mul_pos hp mp)).mp sq
    nlinarith only [mul_le_mul_of_nonneg_left a vp]
  have zn : ‖z*(a₀-r₀)‖≤(2*U/θ)*T := by
    rw [norm_mul]; apply (mul_le_mul zle p₀e (norm_nonneg _) (by positivity)).trans_eq
    dsimp only [T]; rw [ml]; ring
  have vn : ‖v*(a₁-r₁)‖≤(2*J*U/θ)*T := by
    rw [norm_mul]; apply (mul_le_mul vle p₁e (norm_nonneg _) (by positivity)).trans_eq
    dsimp only [T]; rw [ml]; ring
  have en : ‖(v-e*z)*r₁‖≤(2*F*(V*H))*T := by
    rw [norm_mul]; apply (mul_le_mul ve rb (norm_nonneg _) (by positivity)).trans_eq
    dsimp only [T,L]; ring
  have comb : r₀+e*r₁=momentConstant P L m α β := by
    rw [←combine_main_dual p₀ p₁ L m mp.ne' α β qn]
    change _/(q*(m:ℂ))+e*(_/((-q)*(m:ℂ)))=(_-e*_)/(q*(m:ℂ))
    rw [neg_mul,div_neg,mul_neg,sub_div,mul_div_assoc,sub_eq_add_neg]
  have t1 : 1≤T := (one_le_div lp).mpr (Real.log_le_self xp.le)
  have o : ‖y-b₀-b₁‖≤(A*W)*T := (off win W0 R α β base sep').trans (le_mul_of_one_le_right (by positivity) t1)
  change ‖y-momentConstant P L m α β*z‖≤C*X/L
  rw [←comb,show y-(r₀+e*r₁)*z=(y-b₀-b₁)+(b₀-z*a₀)+(b₁-v*a₁)+z*(a₀-r₀)+v*(a₁-r₁)+(v-e*z)*r₁ by ring]
  apply (six_errors _ _ _ _ _ _ o b₀e b₁e zn vn en).trans_eq
  dsimp only [C,T]; ring

/-- Young Lemma 3. The required derivative order is chosen before its bound;
the same constant applies to every normalized window and to the entire bidisc. -/
theorem young_lemma_three (P : Polynomial ℝ) (p₀ : P.eval 0=0) (p₁ : P.eval 1=1)
    {θ K : ℝ} (tp : 0<θ) (th : θ<1/2) (kp : 0<K) :
    ∃ J : ℕ, ∀ W : ℝ, 0≤W → ∃ C : ℝ, 0≤C ∧ ∀ᶠ X : ℝ in atTop, ∀ {w : ℝ → ℂ}, Window X W J w →
    (∀ t∈Icc (X/4) (2*X), ‖w t‖≤1) → ∀ R : ℝ, ∀ α β : ℂ, ‖α‖≤K/Real.log X → ‖β‖≤K/Real.log X →
    ‖youngMoment X R θ P w α β-momentConstant P (Real.log X) (Real.log (X^θ)) α β*(∫ t,w t)‖≤C*X/Real.log X := by
  let D := max K 1
  have D1 : 1≤D := le_max_right .. 
  have Dp : 0<D := by linarith only [D1]
  obtain ⟨J,sep⟩ := young_shifted_separated P p₀ p₁ tp th (by positivity : 0<2*D)
  refine ⟨J,?_⟩; intro W W0
  obtain ⟨C,cp,est⟩ := sep W W0
  refine ⟨C,cp,?_⟩
  filter_upwards [est,Real.tendsto_log_atTop.eventually_gt_atTop (4*D)] with X est lg
  intro w win amp R
  let L := Real.log X
  let r := D/L
  let s := 2*D/L
  have lp : 0<L := by linarith only [lg,Dp]
  have rp : 0<r := div_pos Dp lp
  have sp : 0<s := by dsimp only [s]; positivity
  have rs : r ≤ s := div_le_div_of_nonneg_right (by linarith only [Dp]) lp.le
  have sh : s < 1/2 := (div_lt_iff₀ lp).mpr (by linarith only [lg])
  have small : K/L≤r := div_le_div_of_nonneg_right (le_max_left ..) lp.le
  have edge (a : ℂ) (ha : a∈sphere 0 r) (b : ℂ) (hb : b∈sphere 0 s) :
      ‖youngMoment X R θ P w a b-momentConstant P L (Real.log (X^θ)) a b*(∫ t,w t)‖≤C*X/L := by
    have x := mem_sphere_zero_iff_norm.mp ha
    have y := mem_sphere_zero_iff_norm.mp hb
    apply est win amp R a b (x.le.trans rs) y.le
    have tri : ‖b‖≤‖a+b‖+‖a‖ := by simpa only [add_sub_cancel_left] using norm_sub_le (a+b) a
    have eql : s=r+r := by dsimp [s,r]; ring
    have sep : 1/(2*D*L)≤r := by
      dsimp only [r]; rw [div_le_div_iff₀ (by positivity) lp]
      nlinarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ D1 (n:=2)) lp.le,lp]
    linarith only [x,y,tri,eql,sep]
  have whole := youngMoment_from_circles X R θ L (Real.log (X^θ)) P win.smooth.continuous (∫ t,w t) rp sp (rs.trans_lt sh) sh edge
  intro α β ha hb
  exact whole α (mem_closedBall_zero_iff.mpr (ha.trans small)) β (mem_closedBall_zero_iff.mpr ((hb.trans small).trans rs))

/-- Real integral representative of the regularized divided difference, including zero. -/
theorem shiftQuotient_integral (L : ℝ) (q : ℂ) :
    shiftQuotient L q=(L:ℂ)*(∫ v : ℝ in 0..1, Complex.exp (-(L:ℂ)*q*v)) := by
  by_cases z : q=0
  · simp [z,shiftQuotient_zero]
  by_cases l : L=0
  · simp [l,shiftQuotient_off _ z]
  let a := -(L:ℂ)*q
  have ap : a≠0 := mul_ne_zero (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr l)) z
  have der (v : ℝ) : HasDerivAt (fun u : ℝ ↦ Complex.exp (a*u)) (a*Complex.exp (a*v)) v := by
    have H := ((hasDerivAt_id (v:ℂ)).const_mul a).cexp.comp_ofReal
    simpa only [id_eq,mul_one,mul_comm a (Complex.exp (a*v))] using H
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=1) (fun v _ ↦ der v)
    ((by fun_prop : Continuous (fun v : ℝ ↦ a*Complex.exp (a*v))).intervalIntegrable ..)
  rw [intervalIntegral.integral_const_mul] at h
  simp only [Complex.ofReal_one,Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero] at h
  rw [shiftQuotient_off _ z]
  change _=(L:ℂ)*(∫ v : ℝ in 0..1, Complex.exp (a*v))
  rw [mul_comm a,←eq_div_iff ap] at h
  rw [h]; dsimp only [a]; field_simp [Complex.ofReal_ne_zero.mpr l]; ring

/-- Explicit integral form of Young (3.3), including the removable diagonal. -/
theorem momentConstant_integral {θ X : ℝ} (tp : 0<θ) (xp : 1<X) (P : Polynomial ℝ) (α β : ℂ) :
    momentConstant P (Real.log X) (Real.log (X^θ)) α β =
      1+(1/(θ:ℂ))*(∫ v : ℝ in 0..1, Complex.exp (-(Real.log X:ℂ)*(α+β)*v))*
        residuePolynomial P (Real.log (X^θ)) (-β) (-α) := by
  have lp : (Real.log X:ℂ)≠0 := Complex.ofReal_ne_zero.mpr (Real.log_pos xp).ne'
  have tn : (θ:ℂ)≠0 := Complex.ofReal_ne_zero.mpr tp.ne'
  rw [momentConstant,shiftQuotient_integral,Real.log_rpow (by linarith : 0<X),Complex.ofReal_mul]
  field_simp


end Levinson.Young

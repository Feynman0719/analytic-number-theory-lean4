import GammaRatio
import KernelRectangle
import DiscBound
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
noncomputable section
open Complex Real Set Filter MeasureTheory
open scoped Topology
namespace Levinson.Young

def smoothing (q s : ℂ) := Complex.exp (s^2) * (1-4*s^2/q^2)
def completedPair (a b s : ℂ) := completedRiemannZeta (a+s) * completedRiemannZeta (b+s)
def numerator (a b s : ℂ) := smoothing (a+b-1) s * completedPair a b s / gammaPair a b
def integrand (a b s : ℂ) := numerator a b s / s
def weight (a b : ℂ) (x : ℝ) := (1/(2*(Real.pi:ℂ))) * ∫ y : ℝ,
  let s := (1:ℂ)+y*I
  smoothing (a+b-1) s / s * gammaRatio a b s * (x:ℂ)^(-s)

theorem smoothing_zero (q : ℂ) : smoothing q 0 = 1 := by simp [smoothing]
theorem smoothing_kills {q : ℂ} (hq : q ≠ 0) : smoothing q (-q/2) = 0 := by
  unfold smoothing
  suffices (1:ℂ)-4*(-q/2)^2/q^2=0 by rw [this,mul_zero]
  field_simp
  ring
theorem smoothing_even (q s : ℂ) : smoothing q (-s)=smoothing q s := by simp [smoothing]
theorem completedPair_reflect (a b s : ℂ) :
    completedPair a b (-s)=completedPair (1-b) (1-a) s := by
  unfold completedPair
  rw [show 1-b+s=1-(b+-s) by ring,show 1-a+s=1-(a+-s) by ring,completedRiemannZeta_one_sub,
    completedRiemannZeta_one_sub,mul_comm]

theorem integrand_reflect {a b : ℂ} (ha : a.re<1) (hb : b.re<1) (s : ℂ) :
    integrand a b (-s) = -dualRatio a b*integrand (1-b) (1-a) s := by
  have h := pair_ne (a := 1-b) (b := 1-a) (by simp; linarith) (by simp; linarith)
  unfold integrand numerator dualRatio
  rw [completedPair_reflect,smoothing_even,show 1-b+(1-a)-1=-(a+b-1) by ring]
  simp only [smoothing,neg_sq,div_neg]
  by_cases h' : gammaPair a b=0
  · simp [h']
  · by_cases eq : s=0
    · simp [eq]
    · field_simp

theorem completed_factor {z : ℂ} (hz : 0<z.re) :
    completedRiemannZeta z = Gammaℝ z*riemannZeta z := by
  rw [riemannZeta_def_of_ne_zero (fun h ↦ by simp [h] at hz)]
  field_simp [Gammaℝ_ne_zero_of_re_pos hz]

theorem numerator_zero {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) :
    numerator a b 0 = riemannZeta a*riemannZeta b := by
  simp only [numerator,smoothing_zero,one_mul,completedPair,add_zero,completed_factor ha,completed_factor hb]
  unfold gammaPair
  field_simp [Gammaℝ_ne_zero_of_re_pos ha,Gammaℝ_ne_zero_of_re_pos hb]

theorem integrand_right {a b s : ℂ} (ha : 0<(a+s).re) (hb : 0<(b+s).re) :
    integrand a b s = smoothing (a+b-1) s / s * gammaRatio a b s *
      (riemannZeta (a+s)*riemannZeta (b+s)) := by
  unfold integrand numerator gammaRatio gammaPair completedPair
  rw [completed_factor ha, completed_factor hb]
  ring

/-- At finite height U below the translated poles, the sole interior residue
is the original product. Both horizontal integrals are retained. -/
theorem product_rectangle {a b : ℂ} {U : ℝ} (hU : 0<U) (ha : 0<a.re) (hb : 0<b.re)
    (ha' : a.re<1) (hb' : b.re<1) (ia : U < |a.im|) (ib : U < |b.im|) :
    let f := integrand a b
    let g := integrand (1-b) (1-a)
    (∫ x : ℝ in -1..1, f (x+(-U:ℝ)*I)) - (∫ x : ℝ in -1..1, f (x+U*I)) +
      I*(∫ t : ℝ in -U..U, f (1+t*I)) + I*dualRatio a b*(∫ t : ℝ in -U..U, g (1+t*I)) =
        2*(Real.pi:ℂ)*I*(riemannZeta a*riemannZeta b) := by
  let l : ℂ := ⟨-1,-U⟩
  let r : ℂ := ⟨1,U⟩
  have reg : DifferentiableOn ℂ (numerator a b) (Salt.SW.closedRect l r) := by
    intro s hs
    have bound : s.im ∈ Icc (-U) U := (uIcc_of_le (by linarith : -U≤U)) ▸ hs.2
    have nz {v : ℂ} (i : U < |v.im|) : (v+s).im ≠ 0 := by
      rw [Complex.add_im]
      intro e
      rcases lt_or_ge v.im 0 with h|h
      · rw [abs_of_neg h] at i; linarith [bound.2]
      · rw [abs_of_nonneg h] at i; linarith [bound.1]
    have diff {v : ℂ} (i : U < |v.im|) : DifferentiableAt ℂ (fun w ↦ completedRiemannZeta (v+w)) s :=
      (differentiableAt_completedZeta (fun e ↦ nz i (by simp [e])) (fun e ↦ nz i (by simp [e]))).comp s
        (by fun_prop)
    exact (((by unfold smoothing; fun_prop : DifferentiableAt ℂ (smoothing (a+b-1)) s).mul
      ((diff ia).mul (diff ib))).div_const _).differentiableWithinAt
  have eq := Salt.SW.rectBI_cif_eq (p := 0) reg (by norm_num [l,r]) (by dsimp [l,r]; linarith)
    (by norm_num [l,r]) (by dsimp [l,r]; simp; linarith)
  simp only [sub_zero,numerator_zero ha hb,Salt.SW.rectBI,l,r] at eq
  have left : (∫ t : ℝ in -U..U, integrand a b (-1+t*I)) =
      -dualRatio a b * (∫ t : ℝ in -U..U, integrand (1-b) (1-a) (1+t*I)) := by
    rw [← intervalIntegral.integral_const_mul]
    have rev := intervalIntegral.integral_comp_neg (a := -U) (b := U)
      (fun t : ℝ ↦ -dualRatio a b * integrand (1-b) (1-a) (1+t*I))
    rw [neg_neg] at rev
    rw [← rev]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [← integrand_reflect ha' hb']
    congr 1; push_cast; ring
  dsimp only
  change _ - _ + I* _ - I*(∫ t : ℝ in -U..U, integrand a b (-1+t*I)) = _ at eq
  rw [left] at eq
  simp only [Complex.ofReal_one,mul_assoc] at eq ⊢
  simpa only [sub_neg_eq_add,integrand,mul_neg,neg_mul,mul_assoc] using eq

def vertical (d y : ℝ) : ℂ := (d:ℂ)+y*I
def mellinKernel (a b : ℂ) (d y : ℝ) :=
  smoothing (a+b-1) (vertical d y) / vertical d y * gammaRatio a b (vertical d y)

theorem gammaR_norm_le {z : ℂ} (hz : 0<z.re) :
    ‖Gammaℝ z‖ ≤ Real.pi^(-z.re/2)*Real.Gamma (z.re/2) := by
  rw [Gammaℝ_def,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
  simp only [div_ofNat_re,neg_re]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [div_ofNat_re] using gamma_norm_le_real (z:=z/2) (by rw [div_ofNat_re]; linarith)

private theorem gaussian_poly_integrable (A B : ℝ) :
    Integrable fun y : ℝ ↦ Real.exp (1-y^2)*(A+B*y^2) := by
  have h := integrable_exp_neg_mul_sq (b:=1) zero_lt_one
  have k := integrable_rpow_mul_exp_neg_mul_sq (b:=1) zero_lt_one (s:=2) (by norm_num)
  simp only [neg_one_mul,Real.rpow_ofNat] at h k
  convert ((h.const_mul A).add (k.const_mul B)).const_mul (Real.exp 1) using 1
  ext y
  rw [sub_eq_add_neg,Real.exp_add,Pi.add_apply]
  ring

theorem kernel_integrable {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) :
    Integrable (mellinKernel a b 1) := by
  let q := a+b-1
  let C := (Real.pi^(-(a.re+1)/2)*Real.Gamma ((a.re+1)/2))*
    (Real.pi^(-(b.re+1)/2)*Real.Gamma ((b.re+1)/2))/‖gammaPair a b‖
  let D := 4/‖q‖^2
  have cv : Continuous (vertical 1) := by unfold vertical; fun_prop
  have rv (y : ℝ) : (vertical 1 y).re=1 := by simp [vertical]
  have iv (y : ℝ) : (vertical 1 y).im=y := by simp [vertical]
  have pos (v : ℂ) (h : 0<v.re) (y : ℝ) : 0<(v+vertical 1 y).re := by rw [add_re,rv]; linarith
  have nz (y : ℝ) : vertical 1 y≠0 := fun e ↦ by have := rv y; simp [e] at this
  have cont : Continuous (mellinKernel a b 1) := continuous_iff_continuousAt.mpr fun y ↦ by
    unfold mellinKernel
    apply ContinuousAt.mul
    · apply ContinuousAt.div _ (cv.continuousAt) (nz y)
      unfold smoothing; fun_prop
    · exact (gammaRatio_regular (pos a ha y) (pos b hb y)).continuousAt.comp cv.continuousAt
  apply ((gaussian_poly_integrable (1+D) D).mul_const C).mono' cont.aestronglyMeasurable
  filter_upwards with y
  let s := vertical 1 y
  have re : s.re=1 := rv y
  have im' : s.im=y := iv y
  have sqnorm : ‖s‖^2=1+y^2 := by rw [Complex.sq_norm,Complex.normSq_apply,re,im']; ring
  have expnorm : ‖Complex.exp (s^2)‖=Real.exp (1-y^2) := by
    rw [Complex.norm_exp,pow_two,Complex.mul_re,re,im']; ring_nf
  have gam (v : ℂ) (h : 0<v.re) : ‖Gammaℝ (v+s)‖ ≤
      Real.pi^(-(v.re+1)/2)*Real.Gamma ((v.re+1)/2) := by
    simpa only [s,add_re,rv] using gammaR_norm_le (pos v h y)
  have gg : ‖gammaRatio a b s‖ ≤ C := by
    rw [gammaRatio,norm_div,gammaPair,norm_mul]
    exact div_le_div_of_nonneg_right (mul_le_mul (gam a ha) (gam b hb) (norm_nonneg _) ((norm_nonneg _).trans (gam a ha))) (norm_nonneg _)
  have ss : 1≤‖s‖ := re ▸ Complex.re_le_norm s
  have poly : ‖1-4*s^2/q^2‖ ≤ 1+D+D*y^2 := by
    apply (norm_sub_le ..).trans
    rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat,norm_pow,norm_pow,sqnorm]
    dsimp only [D]; ring_nf; rfl
  change ‖smoothing q s/s * gammaRatio a b s‖ ≤ _
  rw [norm_mul,norm_div,smoothing,norm_mul,expnorm]
  have H := div_le_self (mul_nonneg (Real.exp_pos (1-y^2)).le (norm_nonneg (1-4*s^2/q^2))) ss
  exact mul_le_mul (H.trans (mul_le_mul_of_nonneg_left poly (Real.exp_pos _).le)) gg (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le ((norm_nonneg _).trans poly))

def dsTerm (a : ℂ) (n : ℕ) := (((n:ℂ)+1)^(-a))
private theorem dsNorm (a : ℂ) (n : ℕ) :
    ‖dsTerm a n‖=((n:ℝ)+1)^(-a.re) := by
  unfold dsTerm
  rw [← Complex.ofReal_natCast,← Complex.ofReal_one,← Complex.ofReal_add]
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),neg_re]
private theorem dsSum {a : ℂ} (ha : 1<a.re) : HasSum (dsTerm a) (riemannZeta a) := by
  have h := Complex.summable_one_div_nat_cpow.mpr ha
  have h' := (summable_nat_add_iff 1).mpr h
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow ha]
  unfold dsTerm
  simpa [Complex.cpow_neg,one_div] using h'.hasSum

/-- Both absolutely convergent Dirichlet sums can be exchanged with the
normalized Mellin integral defining the actual smoothing weight. -/
theorem right_double_series {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) :
    HasSum (fun p : ℕ×ℕ ↦ dsTerm a p.1 * dsTerm b p.2 *
      weight a b (((p.1:ℝ)+1)*((p.2:ℝ)+1)))
      (1/(2*(Real.pi:ℂ))*(∫ y : ℝ, integrand a b (vertical 1 y))) := by
  let K := mellinKernel a b 1
  let F := fun (p : ℕ×ℕ) (y : ℝ) ↦ K y *
    (dsTerm (a+vertical 1 y) p.1*dsTerm (b+vertical 1 y) p.2)
  let major := fun (v : ℂ) (n : ℕ) ↦ ((n:ℝ)+1)^(-(v.re+1))
  have pos (v : ℂ) (h : 0<v.re) (y : ℝ) : 1<(v+vertical 1 y).re := by simp [vertical]; linarith
  have splitNorm (p : ℕ×ℕ) (y : ℝ) : ‖F p y‖=‖K y‖*(major a p.1*major b p.2) := by
    simp only [F,norm_mul,dsNorm,major,vertical,add_re,ofReal_re,mul_I_re,ofReal_im,neg_zero,add_zero]
  have hK := kernel_integrable ha hb
  have intF (p : ℕ×ℕ) : Integrable (F p) := by
    apply (hK.norm.mul_const (major a p.1*major b p.2)).mono'
    · apply hK.aestronglyMeasurable.mul
      apply Continuous.aestronglyMeasurable
      unfold dsTerm vertical
      have nonzero (n : ℕ) : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
      fun_prop (disch := first | apply nonzero | left; apply nonzero)
    · exact ae_of_all _ fun y ↦ (splitNorm p y).le
  have summ (v : ℂ) (h : 0<v.re) : Summable (major v) := by
    have h' := (dsSum (pos v h 0)).summable.norm
    simpa [dsNorm,vertical,major] using h'
  have tot := (summ a ha).mul_of_nonneg (summ b hb) (fun _ ↦ by dsimp [major]; positivity)
    (fun _ ↦ by dsimp [major]; positivity)
  have hs := hasSum_integral_of_summable_integral_norm intF (by
    simp only [splitNorm,integral_mul_const]
    exact tot.mul_left _)
  have eq (y : ℝ) : (∑' p, F p y)=integrand a b (vertical 1 y) := by
    rw [integrand_right (by linarith [pos a ha y]) (by linarith [pos b hb y])]
    dsimp only [F]
    rw [tsum_mul_left,← tsum_mul_tsum_of_summable_norm (dsSum (pos a ha y)).summable.norm
      (dsSum (pos b hb y)).summable.norm,(dsSum (pos a ha y)).tsum_eq,(dsSum (pos b hb y)).tsum_eq]
    rfl
  simp_rw [eq] at hs
  apply (hs.mul_left (1/(2*(Real.pi:ℂ)))).congr_fun
  intro p
  change _ = _*(∫ y : ℝ, F p y)
  unfold weight
  have const (n : ℕ) : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  have split (v s : ℂ) (n : ℕ) : dsTerm (v+s) n = dsTerm v n * ((n:ℂ)+1)^(-s) := by
    dsimp only [dsTerm]
    rw [neg_add,Complex.cpow_add _ _ (const n)]
  have eqF : F p = (fun y : ℝ ↦ (dsTerm a p.1*dsTerm b p.2)*
    (smoothing (a+b-1) (vertical 1 y)/vertical 1 y*gammaRatio a b (vertical 1 y)*
    ((((p.1:ℝ)+1)*((p.2:ℝ)+1):ℝ):ℂ)^(-vertical 1 y))) := by
      funext y
      simp only [F,K,mellinKernel,split]
      rw [Complex.ofReal_mul,Complex.mul_cpow_ofReal_nonneg (by positivity) (by positivity)]
      push_cast; ring
  rw [eqF,integral_const_mul]
  simp only [vertical,Complex.ofReal_one]
  ring

theorem gammaR_strip_bound {d e : ℝ} (hd : 0<d) :
    ∃ C : ℝ, 1≤C ∧ ∀ z : ℂ, d≤z.re → z.re≤e → ‖Gammaℝ z‖≤C := by
  let f := fun x : ℝ ↦ Real.pi^(-x/2)*Real.Gamma (x/2)
  have cont : ContinuousOn f (Icc d e) := by
    intro x hx
    have hp : 0<x/2 := by linarith [hx.1]
    have dg := Real.differentiableAt_Gamma (s:=x/2) (fun n eq ↦ by linarith [Nat.cast_nonneg (α:=ℝ) n])
    exact ((by fun_prop (disch := positivity) : ContinuousAt (fun x : ℝ ↦ Real.pi^(-x/2)) x).mul
      (ContinuousAt.comp (f:=fun y : ℝ ↦ y/2) (g:=Real.Gamma) dg.continuousAt (by fun_prop))).continuousWithinAt
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image cont
  refine ⟨max 1 C,le_max_left _ _,fun z hz ze ↦ ?_⟩
  exact (gammaR_norm_le (hd.trans_le hz)).trans ((hC (mem_image_of_mem f ⟨hz,ze⟩)).trans (le_max_right _ _))

private theorem cos_bound (z : ℂ) : ‖Complex.cos z‖ ≤ Real.exp |z.im| := by
  unfold Complex.cos
  rw [norm_div,Complex.norm_ofNat]
  have h := norm_add_le (Complex.exp (z*I)) (Complex.exp (-z*I))
  simp only [Complex.norm_exp,mul_I_re,neg_im,neg_neg] at h
  linarith [Real.exp_le_exp.mpr (le_abs_self z.im),Real.exp_le_exp.mpr (neg_le_abs z.im)]

theorem inverse_gammaR_strip : ∃ C : ℝ, 1≤C ∧ ∀ z : ℂ, 1/8≤z.re → z.re≤1 →
    ‖(Gammaℝ z)⁻¹‖ ≤ C*Real.exp (Real.pi*|z.im|/2) := by
  obtain ⟨C,hC,bd⟩ := gammaR_strip_bound (d:=1) (e:=2) zero_lt_one
  refine ⟨C,hC,fun z lo hi ↦ ?_⟩
  have eq := Gammaℝ_one_sub_mul_Gammaℝ_one_add (1-z)
  rw [show 1-(1-z)=z by ring,show 1+(1-z)=2-z by ring] at eq
  have nz := Gammaℝ_ne_zero_of_re_pos (s:=z) (by linarith)
  have ne := Gammaℝ_ne_zero_of_re_pos (s:=2-z) (by simp; linarith)
  have ncos : Complex.cos ((Real.pi:ℂ)*(1-z)/2)≠0 := by
    intro zero
    rw [zero,inv_zero] at eq
    exact mul_ne_zero nz ne eq
  have id : (Gammaℝ z)⁻¹ = Gammaℝ (2-z)*Complex.cos ((Real.pi:ℂ)*(1-z)/2) := by
    field_simp [ncos,nz] at eq ⊢
    linear_combination -eq
  rw [id,norm_mul]
  apply mul_le_mul (bd _ (by simp; linarith) (by simp; linarith)) _ (norm_nonneg _) (by linarith)
  apply (cos_bound _).trans_eq
  congr 1
  simp [Complex.mul_im,abs_mul,abs_div,abs_of_pos Real.pi_pos]

/-- Polynomial growth for the completed function on the full horizontal
segment, including points to the left of the critical strip. -/
theorem completed_strip : ∃ C : ℝ, 1≤C ∧ ∀ z : ℂ, -1≤z.re → z.re≤2 → 1≤|z.im| →
    ‖completedRiemannZeta z‖ ≤ C*(2+‖z‖)^2 := by
  obtain ⟨C,hC,bd⟩ := gammaR_strip_bound (d:=1/2) (e:=2) (by norm_num)
  have right {z : ℂ} (lo : 1/2≤z.re) (hi : z.re≤2) (im' : 1≤|z.im|) :
      ‖completedRiemannZeta z‖ ≤ C*42*(1+‖z‖)^2 := by
    have dist : 1≤‖z-1‖ := im'.trans (by simpa using abs_im_le_norm (z-1))
    have nz : z≠1 := fun eq ↦ by simp [eq] at dist; linarith
    rw [completed_factor (by linarith),riemannZeta_eq_inv_sub_mul nz,norm_mul,norm_mul,norm_inv]
    have invN : ‖z-1‖⁻¹≤1 := inv_le_one_of_one_le₀ dist
    calc
      _ ≤ C*(1*(42*(1+‖z‖)^2)) := by
        gcongr
        · exact bd _ lo hi
        · exact ShortPrimes.disc_zeta_growth (by linarith)
      _ = _ := by ring
  refine ⟨C*42,by linarith,fun z l h hi ↦ ?_⟩
  rcases le_or_gt (1/2:ℝ) z.re with lo|lo
  · exact (right lo h hi).trans (by gcongr; linarith)
  · rw [← completedRiemannZeta_one_sub z]
    have b := right (z:=1-z) (by simp; linarith) (by simp; linarith) (by simpa using hi)
    apply b.trans
    have bd' := norm_sub_le (1:ℂ) z
    rw [norm_one] at bd'
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply pow_le_pow_left₀ (by positivity) (by linarith)

theorem smoothing_norm (q s : ℂ) :
    ‖smoothing q s‖ ≤ Real.exp (s.re^2-s.im^2) * (1+4*‖s‖^2/‖q‖^2) := by
  unfold smoothing
  rw [norm_mul,Complex.norm_exp,show (s^2).re=s.re^2-s.im^2 by simp [pow_two,Complex.mul_re]]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  have bd := norm_sub_le (1:ℂ) (4*s^2/q^2)
  rw [norm_one,norm_div,norm_mul,Complex.norm_ofNat,norm_pow,norm_pow] at bd
  exact bd

/-- Unshifted completed-zeta arguments on a dyadic height interval. -/
structure OnBlock (T : ℝ) (z : ℂ) : Prop where
  re_lo : 1/4 ≤ z.re
  re_hi : z.re ≤ 3/4
  im_lo : 2*T ≤ |z.im|
  im_hi : |z.im| ≤ 5*T

private theorem completed_away : ∃ C : ℝ, 1≤C ∧ ∀ z : ℂ, -1≤z.re → z.re≤2 →
    1/4≤‖z‖ → 1/4≤‖z-1‖ → ‖completedRiemannZeta z‖≤C*(2+‖z‖)^2 := by
  obtain ⟨C,hC,bd⟩ := gammaR_strip_bound (d:=1/2) (e:=2) (by norm_num)
  have rt {z : ℂ} (lo : 1/2≤z.re) (hi : z.re≤2) (dist : 1/4≤‖z-1‖) :
      ‖completedRiemannZeta z‖ ≤ (C*168)*(1+‖z‖)^2 := by
    have nz : z≠1 := fun eq ↦ by norm_num [eq] at dist
    rw [completed_factor (by linarith),riemannZeta_eq_inv_sub_mul nz,norm_mul,norm_mul,norm_inv]
    have invN : ‖z-1‖⁻¹≤4 := by
      rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0<‖z-1‖)]; linarith
    calc
      _ ≤ C*(4*(42*(1+‖z‖)^2)) := mul_le_mul (bd _ lo hi)
        (mul_le_mul invN (ShortPrimes.disc_zeta_growth (by linarith)) (norm_nonneg _) (by norm_num))
        (by positivity) (by linarith)
      _ = _ := by ring
  refine ⟨C*168,by linarith,fun z lo hi d0 d1 ↦ ?_⟩
  rcases le_or_gt (1/2:ℝ) z.re with e|e
  · exact (rt e hi d1).trans (by gcongr; linarith)
  · rw [← completedRiemannZeta_one_sub z]
    have h := rt (z:=1-z) (by simp; linarith) (by simp; linarith) (by simpa using d0)
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply pow_le_pow_left₀ (by positivity)
    linarith [norm_sub_le (1:ℂ) z,norm_one (α:=ℂ)]

private theorem contour_away {T : ℝ} (hT : 2≤T) {z s : ℂ} (hz : OnBlock T z)
    (hx : |s.re|≤1) (edge : |s.re|=1 ∨ |s.im|=T) :
    -1≤(z+s).re ∧ (z+s).re≤2 ∧ 1/4≤‖z+s‖ ∧ 1/4≤‖z+s-1‖ := by
  obtain ⟨lo,hi,imlo,_⟩ := hz
  obtain ⟨sx,sx'⟩ := abs_le.mp hx
  refine ⟨by simp; linarith,by simp; linarith,?_⟩
  rcases edge with ex|ey
  · rcases abs_choice s.re with u|u
    all_goals
      have p := abs_re_le_norm (z+s)
      have q := abs_re_le_norm (z+s-1)
      simp only [sub_re,add_re,one_re] at p q
      constructor <;> rcases abs_le.mp p with ⟨pl,pr⟩ <;> rcases abs_le.mp q with ⟨ql,qr⟩ <;> linarith
  · have e := abs_sub (z+s).im s.im
    rw [add_im,add_sub_cancel_right,ey] at e
    have p := abs_im_le_norm (z+s)
    have q := abs_im_le_norm (z+s-1)
    simp only [sub_im,one_im,sub_zero] at q
    rw [add_im] at p q
    constructor <;> linarith

/-- One common bound for both horizontal sides and both vertical tails.
For the left tail the completed functions themselves are reflected in
'completed_away', so the same original gamma denominator is retained. -/
theorem contour_envelope : ∃ K : ℝ, 1≤K ∧ ∀ {T : ℝ} {a b s : ℂ},
    2≤T → OnBlock T a → OnBlock T b → 1/T≤‖a+b-1‖ →
    |s.re|≤1 → T≤|s.im| → (|s.re|=1 ∨ |s.im|=T) →
    ‖integrand a b s‖ ≤ K*|s.im|^8 * Real.exp (1+5*Real.pi*|s.im|-s.im^2) := by
  obtain ⟨C,hC,comp⟩ := completed_away
  obtain ⟨D,hD,invG⟩ := inverse_gammaR_strip
  have eC : 1≤C*100 := by linarith
  have eD := one_le_pow₀ hD (n:=2)
  have c2 := one_le_pow₀ eC (n:=2)
  refine ⟨17*(C*100)^2*D^2,one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) c2) eD,?_⟩
  intro T a b s hT ha hb hq hx hy edge
  let Y := |s.im|
  have Y1 : 1≤Y := by dsimp [Y]; linarith
  have Y0 : 0≤Y := by linarith
  have ns : ‖s‖≤2*Y := by linarith [norm_le_abs_re_add_abs_im s]
  have qpos : 0<‖a+b-1‖ := lt_of_lt_of_le (by positivity) hq
  have invq : 1/‖a+b-1‖≤Y := by
    have t := (div_le_iff₀ (by linarith : 0<T)).mp hq
    rw [div_le_iff₀ qpos]
    nlinarith [mul_le_mul_of_nonneg_right hy qpos.le]
  have bd (z : ℂ) (h : OnBlock T z) : ‖completedRiemannZeta (z+s)‖ ≤ C*100*Y^2 := by
    obtain ⟨l,r,z0,z1⟩ := contour_away hT h hx edge
    apply (comp _ l r z0 z1).trans
    have nz : ‖z‖≤6*Y := by
      have := norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg (by linarith [h.re_lo] : 0≤z.re)] at this
      linarith [h.re_hi,h.im_hi]
    have sz := norm_add_le z s
    calc
      _ ≤ C*(10*Y)^2 := by gcongr 2; linarith
      _ = _ := by ring
  have invz (z : ℂ) (h : OnBlock T z) : ‖(Gammaℝ z)⁻¹‖ ≤ D*Real.exp (Real.pi*5*Y/2) := by
    apply (invG _ (by linarith [h.re_lo]) (by linarith [h.re_hi])).trans
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    apply Real.exp_le_exp.mpr
    rw [mul_assoc Real.pi]
    gcongr; linarith [h.im_hi]
  have gs : ‖(gammaPair a b)⁻¹‖ ≤ D^2*Real.exp (5*Real.pi*Y) := by
    rw [gammaPair,mul_inv,norm_mul]
    apply (mul_le_mul (invz a ha) (invz b hb) (norm_nonneg _) (by positivity)).trans_eq
    rw [mul_mul_mul_comm,← Real.exp_add,pow_two]; ring_nf
  have sn : ‖s‖⁻¹≤1 := inv_le_one_of_one_le₀ (Y1.trans (abs_im_le_norm s))
  have sm : ‖smoothing (a+b-1) s‖ ≤ Real.exp (1-s.im^2)*(17*Y^4) := by
    apply (smoothing_norm _ _).trans
    apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
    · apply Real.exp_le_exp.mpr
      nlinarith [sq_abs s.re,mul_self_le_mul_self (abs_nonneg s.re) hx]
    · rw [show 4*‖s‖^2/‖a+b-1‖^2=4*(‖s‖*(1/‖a+b-1‖))^2 by ring]
      have b' := mul_le_mul ns invq (by positivity) (by positivity)
      have sq := pow_le_pow_left₀ (by positivity) b' 2
      have y4 := one_le_pow₀ Y1 (n:=4)
      nlinarith
  change ‖smoothing _ s*(completedRiemannZeta (a+s)*completedRiemannZeta (b+s))/gammaPair a b/s‖ ≤ _
  rw [div_eq_mul_inv,div_eq_mul_inv]
  simp only [norm_mul]
  calc
    _ ≤ (Real.exp (1-s.im^2)*(17*Y^4)*((C*100*Y^2)*(C*100*Y^2))*(D^2*Real.exp (5*Real.pi*Y)))*1 := by
      have cp := mul_le_mul (bd a ha) (bd b hb) (norm_nonneg _) ((norm_nonneg _).trans (bd a ha))
      have h1 := mul_le_mul sm cp (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ((norm_nonneg _).trans sm)
      have h2 := mul_le_mul h1 gs (norm_nonneg _) ((by positivity : 0≤‖smoothing (a+b-1) s‖*(‖completedRiemannZeta (a+s)‖*‖completedRiemannZeta (b+s)‖)).trans h1)
      exact mul_le_mul h2 (by simpa only [norm_inv] using sn) (norm_nonneg _) (by positivity)
    _ = _ := by
      exact (show _ = 17*(C*100)^2*D^2*Y^8*(Real.exp (1-s.im^2)*Real.exp (5*Real.pi*Y)) by ring).trans
        (by rw [← Real.exp_add]; dsimp [Y]; ring_nf)

/-- Dominate polynomial and linear exponential losses by a retained Gaussian. -/
theorem gaussian_power (K c : ℝ) (k A : ℕ) (κ : ℝ) (hκ : 0<κ) :
    ∀ᶠ Y : ℝ in atTop, K*Y^k*Real.exp (1+c*Y-κ*Y^2) ≤
      (1/Y^A)*Real.exp (-(κ/2)*Y^2) := by
  have H := (isLittleO_pow_exp_atTop (n:=k+A)).bound zero_lt_one
  filter_upwards [H,eventually_ge_atTop (1:ℝ),eventually_ge_atTop K,
    eventually_ge_atTop ((c+3)/(κ/2))] with Y H y1 yK yc
  have Y0 : 0<Y := by linarith
  have pol : Y^(k+A)≤Real.exp Y := by
    simpa only [Real.norm_of_nonneg (pow_nonneg Y0.le _),Real.norm_of_nonneg (Real.exp_pos _).le,one_mul] using H
  have expK : K≤Real.exp Y := by linarith [Real.add_one_le_exp Y]
  have dec : Y+Y+(1+c*Y-κ*Y^2)≤ -(κ/2)*Y^2 := by
    have b := (div_le_iff₀ (by linarith : 0<κ/2)).mp yc
    nlinarith [mul_le_mul_of_nonneg_right b Y0.le]
  rw [one_div,inv_mul_eq_div,le_div_iff₀ (pow_pos Y0 A)]
  calc
    _ = K*Y^(k+A)*Real.exp (1+c*Y-κ*Y^2) := by rw [pow_add]; ring
    _ ≤ Real.exp Y*Real.exp Y*Real.exp (1+c*Y-κ*Y^2) := by gcongr
    _ ≤ _ := by rw [← Real.exp_add,← Real.exp_add]; exact Real.exp_le_exp.mpr dec

theorem contour_rapid (A : ℕ) : ∀ᶠ T : ℝ in atTop, ∀ a b s : ℂ,
    OnBlock T a → OnBlock T b → 1/T≤‖a+b-1‖ → |s.re|≤1 → T≤|s.im| →
    (|s.re|=1 ∨ |s.im|=T) → ‖integrand a b s‖ ≤ (1/T^A)*Real.exp (-(1/2)*s.im^2) := by
  obtain ⟨K,_,env⟩ := contour_envelope
  obtain ⟨Y₀,hY⟩ := eventually_atTop.mp (gaussian_power K (5*Real.pi) 8 A 1 zero_lt_one)
  filter_upwards [eventually_ge_atTop Y₀,eventually_ge_atTop (2:ℝ)] with T h₀ hT
  intro a b s ha hb hq hx hy edge
  apply (env hT ha hb hq hx hy edge).trans
  have est := hY |s.im| (h₀.trans hy)
  simp only [sq_abs,one_mul] at est
  apply est.trans
  gcongr

private theorem line_cont {a b : ℂ} {T x : ℝ} (ha : OnBlock T a) (hb : OnBlock T b) (hx : |x|=1) :
    Continuous (fun y ↦ integrand a b (vertical x y)) := by
  have cv : Continuous (vertical x) := by unfold vertical; fun_prop
  apply continuous_iff_continuousAt.mpr
  intro y
  have rs : (vertical x y).re=x := by simp [vertical]
  have nx : x≠0 := by intro e; simp [e] at hx
  have n (v : ℂ) (h : OnBlock T v) : v+vertical x y≠0 ∧ v+vertical x y≠1 := by
    rcases abs_choice x with ex|ex
    all_goals constructor <;> intro e <;> have hh := congrArg Complex.re e <;>
      simp only [add_re,rs,zero_re,one_re] at hh <;> linarith [h.re_lo,h.re_hi]
  have cc (v : ℂ) (h : OnBlock T v) : ContinuousAt (fun y ↦ completedRiemannZeta (v+vertical x y)) y :=
    ContinuousAt.comp (f:=fun y ↦ v+vertical x y) (g:=completedRiemannZeta)
      (differentiableAt_completedZeta (n v h).1 (n v h).2).continuousAt (cv.continuousAt.const_add v)
  unfold integrand numerator completedPair
  apply ContinuousAt.div _ cv.continuousAt (fun e ↦ nx (by simpa [e] using rs.symm))
  apply ContinuousAt.div_const
  apply ContinuousAt.mul _ ((cc a ha).mul (cc b hb))
  unfold smoothing; fun_prop

private theorem line_tail {f : ℝ → ℂ} (cf : Continuous f) {T B : ℝ} (hT : 0≤T) (hB : 0≤B)
    (bd : ∀ y, T≤|y| → ‖f y‖≤ B*Real.exp (-(1/2)*y^2)) :
    ‖(∫ y, f y)-(∫ y in -T..T, f y)‖ ≤ B*(∫ y : ℝ, Real.exp (-(1/2)*y^2)) := by
  let S := Ioc (-T) T
  have ms : MeasurableSet S := measurableSet_Ioc
  have gi := (integrable_exp_neg_mul_sq (b:=(1/2:ℝ)) (by norm_num)).const_mul B
  have ab : ∀ᵐ y ∂volume.restrict Sᶜ, ‖f y‖≤B*Real.exp (-(1/2)*y^2) := by
    apply (ae_restrict_iff' ms.compl).mpr
    filter_upwards with y hy
    apply bd
    by_contra! l
    exact hy ⟨(abs_lt.mp l).1,(abs_lt.mp l).2.le⟩
  have ic : IntegrableOn f Sᶜ := gi.integrableOn.mono' cf.aestronglyMeasurable ab
  have i : Integrable f := by
    rw [← integrableOn_univ,← union_compl_self S,integrableOn_union]
    exact ⟨cf.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self,ic⟩
  rw [intervalIntegral.integral_of_le (by linarith),← setIntegral_compl ms i]
  apply (norm_integral_le_integral_norm ..).trans
  apply (integral_mono_ae ic.norm gi.integrableOn ab).trans
  rw [← integral_const_mul]
  exact setIntegral_le_integral gi (ae_of_all _ fun _ ↦ by positivity)

def weightedSeries (a b : ℂ) := ∑' p : ℕ×ℕ, dsTerm a p.1*dsTerm b p.2*
    weight a b (((p.1:ℝ)+1)*((p.2:ℝ)+1))

theorem weightedSeries_line {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) :
    weightedSeries a b = 1/(2*(Real.pi:ℂ))*(∫ y, integrand a b (vertical 1 y)) :=
  (right_double_series ha hb).tsum_eq

private theorem reflected_line {a b : ℂ} (ha : a.re<1) (hb : b.re<1) (y : ℝ) :
    integrand a b (vertical (-1) y) =
      -dualRatio a b*integrand (1-b) (1-a) (vertical 1 (-y)) := by
  rw [← integrand_reflect ha hb]
  congr 1; simp [vertical,add_comm]

/-- Young, Lemma 4, with both infinite Dirichlet sums and an arbitrarily
power-saving remainder uniform on the indicated separated shifts. -/
theorem product_afe (A : ℕ) : ∃ C : ℝ, ∀ᶠ T : ℝ in atTop, ∀ a b : ℂ,
    OnBlock T a → OnBlock T b → 1/T≤‖a+b-1‖ →
    ‖riemannZeta a*riemannZeta b-weightedSeries a b-dualRatio a b*weightedSeries (1-b) (1-a)‖
      ≤ C/T^A := by
  let J := ∫ y : ℝ, Real.exp (-(1/2)*y^2)
  refine ⟨(4+2*J)/(2*Real.pi),?_⟩
  filter_upwards [contour_rapid A,eventually_ge_atTop (2:ℝ)] with T rapid T2
  intro a b ha hb hq
  let B := 1/T^A
  let f := fun x y ↦ integrand a b (vertical x y)
  let full := fun x ↦ ∫ y : ℝ, f x y
  let part := fun x ↦ ∫ y : ℝ in -T..T, f x y
  let hor := fun y ↦ ∫ x : ℝ in -1..1, f x y
  let Z := riemannZeta a*riemannZeta b
  have a0 : 0<a.re := by linarith [ha.re_lo]
  have b0 : 0<b.re := by linarith [hb.re_lo]
  have a1 : a.re<1 := by linarith [ha.re_hi]
  have b1 : b.re<1 := by linarith [hb.re_hi]
  have t0 : 0<T := by linarith
  have bpos : 0≤B := by dsimp [B]; positivity
  have tail (x : ℝ) (hx : |x|=1) : ‖full x-part x‖≤B*J := by
    apply line_tail (line_cont ha hb hx) t0.le bpos
    intro y hy
    have H := rapid a b (vertical x y) ha hb hq
    simp only [vertical,add_re,add_im,mul_I_re,mul_I_im,ofReal_re,ofReal_im,neg_zero,add_zero,zero_add] at H
    exact H hx.le hy (Or.inl hx)
  have hbnd (y : ℝ) (hy : |y|=T) : ‖hor y‖≤2*B := by
    have h : ∀ x ∈ uIoc (-1:ℝ) 1, ‖f x y‖≤B := by
      intro x hx
      rw [uIoc_of_le (by norm_num)] at hx
      have H := rapid a b (vertical x y) ha hb hq
      simp only [vertical,add_re,add_im,mul_I_re,mul_I_im,ofReal_re,ofReal_im,neg_zero,add_zero,zero_add] at H
      apply (H (abs_le.mpr ⟨hx.1.le,hx.2⟩) hy.ge (Or.inr hy)).trans
      exact mul_le_of_le_one_right bpos (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y]))
    have hp := intervalIntegral.norm_integral_le_of_norm_le_const h
    norm_num at hp
    exact hp.trans_eq (by ring)
  let g := fun y ↦ integrand (1-b) (1-a) (vertical 1 y)
  have fullL : full (-1) = -dualRatio a b * ∫ y, g y := by
    dsimp only [full,f]; simp_rw [reflected_line a1 b1]
    rw [integral_const_mul,integral_neg_eq_self g volume]
  have partL : part (-1) = -dualRatio a b*(∫ y in -T..T, g y) := by
    dsimp only [part,f]; simp_rw [reflected_line a1 b1]
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_neg g,neg_neg]
  let P : ℂ := 2*(Real.pi:ℂ)
  have pn : P≠0 := by dsimp [P]; exact mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)
  have rect := product_rectangle (a:=a) (b:=b) t0 a0 b0 a1 b1 (by linarith [ha.im_lo]) (by linarith [hb.im_lo])
  change hor (-T)-hor T+I*part 1+I*dualRatio a b*(∫ y in -T..T,g y) = P*I*Z at rect
  have res : P*I*(Z-weightedSeries a b-dualRatio a b*weightedSeries (1-b) (1-a)) =
      hor (-T)-hor T+I*(part 1-full 1)-I*(part (-1)-full (-1)) := by
    rw [weightedSeries_line a0 b0,weightedSeries_line (by simp; linarith : 0<(1-b).re) (by simp; linarith : 0<(1-a).re)]
    change P*I*(Z-(1/P*full 1)-dualRatio a b*(1/P*∫ y,g y)) = _
    rw [partL,fullL]
    field_simp [pn]
    linear_combination -rect
  have Tm := hbnd (-T) (by simp [abs_of_pos t0])
  have Tp := hbnd T (abs_of_pos t0)
  have tr := tail 1 (by norm_num)
  have tl := tail (-1) (by norm_num)
  rw [norm_sub_rev] at tr tl
  have total := calc
    ‖hor (-T)-hor T+I*(part 1-full 1)-I*(part (-1)-full (-1))‖ ≤
        ‖hor (-T)‖+‖hor T‖+‖I*(part 1-full 1)‖+‖I*(part (-1)-full (-1))‖ := by
      grw [norm_sub_le,norm_add_le,norm_sub_le]
    _ ≤ 2*B+2*B+B*J+B*J := by simp only [norm_mul,norm_I,one_mul]; gcongr
  rw [← res,norm_mul,norm_mul,norm_I,mul_one] at total
  have PP : ‖P‖=2*Real.pi := by simp [P]
  rw [PP] at total
  change ‖Z-_-_‖ ≤ _
  apply (le_div_iff₀ (pow_pos t0 A)).mpr
  apply (le_div_iff₀ (by positivity : 0<2*Real.pi)).mpr
  dsimp only [B] at total
  field_simp [ne_of_gt t0] at total
  linarith only [total]

theorem OnBlock.norm_le {T : ℝ} {a : ℂ} (h : OnBlock T a) (ht : 2≤T) : ‖a‖≤6*T := by
  have b := norm_le_abs_re_add_abs_im a
  rw [abs_of_nonneg (by linarith [h.re_lo] : 0≤a.re)] at b
  linarith [h.im_hi,h.re_hi]

set_option maxHeartbeats 1500000 in
/-- The Mellin Gaussian pays for both the central transport and the
remote part of the vertical line, uniformly for bounded real shifts. -/
theorem gamma_gaussian (D : ℝ) : ∃ K : ℝ, 1≤K ∧ ∀ {T y : ℝ} {a b w : ℂ},
    2≤T → OnBlock T a → OnBlock T b → -1≤w.re → w.re≤D → ‖w‖≤D+|y| →
    1/8≤(a+w).re → 1/8≤(b+w).re →
    ‖gammaRatio a b w‖ ≤ K*T^w.re*Real.exp (y^2/4) := by
  let C := 100+|Real.eulerMascheroniConstant|+‖Complex.log (Real.pi:ℂ)‖
  let E := 5*Real.pi+1
  have c0 : 0≤C := by dsimp [C]; positivity
  have e0 : 0≤E := by dsimp [E]; positivity
  obtain ⟨P,hP,bdP⟩ := gammaR_strip_bound (d:=1/8) (e:=D+1) (by norm_num)
  obtain ⟨V,hV,bdV⟩ := inverse_gammaR_strip
  let K₁ := Real.exp (2*C*D+4*C^2)
  let K₂ := (P^2*V^2)*Real.exp (2*E*D+4*E^2)
  refine ⟨max 1 (max K₁ K₂),le_max_left _ _,?_⟩
  intro T y a b w hT ha hb wr wr' nw aw bw
  have t : 0<T := by linarith
  have tp := Real.rpow_pos_of_pos t w.re
  have sqe (c : ℝ) : 2*c*|y| ≤ y^2/4+4*c^2 := by nlinarith [sq_nonneg (|y|/2-2*c),sq_abs y]
  by_cases small : ‖w‖≤T/2
  · have bd := heightRatio_derivative hT ha.im_lo hb.im_lo (ha.norm_le hT) (hb.norm_le hT) small 0
    simp only [iteratedDeriv_zero,heightRatio,zero_mul,add_zero,sub_zero,Nat.factorial_zero,
      Nat.cast_one,one_mul,pow_zero,div_one] at bd
    apply bd.trans
    rw [mul_pow,← Real.rpow_mul_natCast t.le,← Real.exp_nat_mul]
    norm_num only [Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num : (2:ℝ)≠0)]
    calc
      _ ≤ T^w.re*(Real.exp (2*C*D+4*C^2)*Real.exp (y^2/4)) := by
        rw [← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ tp.le
        apply Real.exp_le_exp.mpr
        change 2*(C*‖w‖) ≤ _
        linarith [mul_le_mul_of_nonneg_left nw c0,sqe C]
      _ ≤ _ := by rw [← mul_assoc,mul_comm (T^w.re)]; gcongr; exact (le_max_left K₁ K₂).trans (le_max_right _ _)
  · have time : T ≤ 2*(D+|y|) := by linarith [not_le.mp small]
    have bd (v : ℂ) (h : OnBlock T v) : ‖(Gammaℝ v)⁻¹‖ ≤ V*Real.exp (5*Real.pi*T/2) := by
      apply (bdV _ (by linarith [h.re_lo]) (by linarith [h.re_hi])).trans
      rw [show 5*Real.pi*T/2=Real.pi*(5*T)/2 by ring]
      gcongr; exact h.im_hi
    have p1 := bdP _ aw (by simp; linarith [ha.re_hi])
    have p2 := bdP _ bw (by simp; linarith [hb.re_hi])
    have crude : ‖gammaRatio a b w‖ ≤ P^2*V^2*Real.exp (5*Real.pi*T) := by
      rw [gammaRatio,div_eq_mul_inv,gammaPair,gammaPair,mul_inv]
      simp only [norm_mul]
      calc
        _ ≤ (P*P)*((V*Real.exp (5*Real.pi*T/2))*(V*Real.exp (5*Real.pi*T/2))) := by
          have hn := mul_le_mul p1 p2 (norm_nonneg _) (by linarith : 0≤P)
          have hd := mul_le_mul (bd a ha) (bd b hb) (norm_nonneg _) ((norm_nonneg _).trans (bd a ha))
          exact mul_le_mul hn hd (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = _ := by
          rw [show V*Real.exp (5*Real.pi*T/2)*(V*Real.exp (5*Real.pi*T/2))=V^2*(Real.exp (5*Real.pi*T/2)*Real.exp (5*Real.pi*T/2)) by ring,← Real.exp_add]
          ring_nf
    have tInv : 1 ≤ T^w.re*Real.exp T := by
      have p := Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤T) wr
      rw [Real.rpow_neg_one] at p
      calc
        _ = T⁻¹*T := (inv_mul_cancel₀ t.ne').symm
        _ ≤ _ := mul_le_mul p (by linarith [Real.add_one_le_exp T]) t.le tp.le
    apply crude.trans
    calc
      _ ≤ (P^2*V^2*Real.exp (5*Real.pi*T))*(T^w.re*Real.exp T) := le_mul_of_one_le_right (by positivity) tInv
      _ = (P^2*V^2)*T^w.re*Real.exp (E*T) := by dsimp [E]; rw [add_mul,one_mul,Real.exp_add]; ring
      _ ≤ (P^2*V^2)*T^w.re*(Real.exp (2*E*D+4*E^2)*Real.exp (y^2/4)) := by
        rw [← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        linarith [mul_le_mul_of_nonneg_left time e0,sqe E]
      _ = K₂*T^w.re*Real.exp (y^2/4) := by dsimp [K₂]; ring
      _ ≤ _ := by gcongr; exact (le_max_right K₁ K₂).trans (le_max_right _ _)

/-- Infinite rectangular shift from a uniform Gaussian envelope at large
heights. The given rectangle identity specifies the exact residue. -/
theorem rectangle_limit (f : ℂ → ℂ) {d e : ℝ} (de : d≤e) (c : ℂ)
    (ends : ∀ x ∈ ({d,e}:Set ℝ), Continuous (fun y ↦ f (vertical x y)))
    (decay : ∀ᶠ H : ℝ in atTop, ∀ x ∈ Icc d e, ∀ y : ℝ, |y|=H →
      ‖f (vertical x y)‖ ≤ Real.exp (-(1/2)*y^2))
    (rect : ∀ H : ℝ, 0<H → Salt.SW.rectBI ⟨d,-H⟩ ⟨e,H⟩ f = c) :
    I*(∫ y : ℝ, f (vertical e y))-I*(∫ y : ℝ, f (vertical d y))=c := by
  obtain ⟨H₀,h₀⟩ := eventually_atTop.mp decay
  let hor := fun y ↦ ∫ x in d..e, f (vertical x y)
  let line := fun x (Y : ℝ) ↦ ∫ y in -Y..Y, f (vertical x y)
  have intg (x : ℝ) (hx : x ∈ ({d,e}:Set ℝ)) (ix : x ∈ Icc d e) : Integrable (fun y ↦ f (vertical x y)) := by
    let M := max 1 H₀
    let S := Ioc (-M) M
    have ms : MeasurableSet S := measurableSet_Ioc
    rw [← integrableOn_univ,← union_compl_self S,integrableOn_union]
    refine ⟨(ends x hx).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self,?_⟩
    apply (integrable_exp_neg_mul_sq (b:=(1/2:ℝ)) (by norm_num)).integrableOn.mono' (ends x hx).aestronglyMeasurable
    apply (ae_restrict_iff' ms.compl).mpr
    filter_upwards with y hy
    apply h₀ _ _ x ix y rfl
    apply (le_max_right 1 H₀).trans
    by_contra! ly
    exact hy ⟨(abs_lt.mp ly).1,(abs_lt.mp ly).2.le⟩
  have ln (x : ℝ) (hx : x ∈ ({d,e}:Set ℝ)) (ix : x ∈ Icc d e) :
      Tendsto (line x) atTop (𝓝 (∫ y, f (vertical x y))) :=
    intervalIntegral_tendsto_integral (intg x hx ix) tendsto_neg_atTop_atBot tendsto_id
  have gz : Tendsto (fun H : ℝ ↦ Real.exp (-(1/2)*H^2)*|e-d|) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp ((tendsto_pow_atTop (α:=ℝ) (n:=2) (by decide)).const_mul_atTop_of_neg (by norm_num : -(1/2:ℝ)<0))
    simpa using h.mul_const |e-d|
  have hn (sign : ℝ → ℝ) (abs' : ∀ H : ℝ, 0≤H → |sign H|=H) :
      Tendsto (fun H ↦ hor (sign H)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ gz
    filter_upwards [decay,eventually_ge_atTop (0:ℝ)] with H h p
    have hsq : (sign H)^2=H^2 := by rw [← sq_abs (sign H),abs' H p]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [uIoc_of_le de] at hx
    simpa only [hsq] using h _ ⟨hx.1.le,hx.2⟩ _ (abs' H p)
  have bot := hn (-·) (fun _ h ↦ by simp [abs_of_nonneg h])
  have top := hn id (fun _ h ↦ abs_of_nonneg h)
  have L := (((bot.sub top).add ((ln e (by simp) ⟨de,le_rfl⟩).const_mul I)).sub
    ((ln d (by simp) ⟨le_rfl,de⟩).const_mul I))
  have lc : Tendsto (fun H : ℝ ↦ Salt.SW.rectBI ⟨d,-H⟩ ⟨e,H⟩ f) atTop (𝓝 c) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with H h using (rect H h).symm
  exact tendsto_nhds_unique (by simpa only [hor,line,vertical,Salt.SW.rectBI,sub_zero,zero_add,id_eq,Pi.neg_apply] using L) lc

/-- Both branches of the approximate functional equation in common-denominator
form. The dual branch uses c=1-a-b and the same even smoothing polynomial. -/
def kernelAt (q a b c : ℂ) (x : ℝ) (s : ℂ) :=
  smoothing q s / s * gammaRatio a b (s+c) * (x:ℂ)^(-s)
def weightOn (q a b c : ℂ) (x d : ℝ) :=
  (1/(2*(Real.pi:ℂ)))*(∫ y : ℝ, kernelAt q a b c x (vertical d y))

theorem weight_one (a b : ℂ) (x : ℝ) :
    weight a b x = weightOn (a+b-1) a b 0 x 1 := by
  simp [weight,weightOn,kernelAt,vertical]

theorem dual_weight_one {a b : ℂ} (ha : a.re<1) (hb : b.re<1) (x : ℝ) :
    dualRatio a b * weight (1-b) (1-a) x = weightOn (a+b-1) a b (1-a-b) x 1 := by
  rw [weight,weightOn,mul_left_comm]
  apply congrArg (fun z : ℂ ↦ 1/(2*(Real.pi:ℂ))*z)
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  let s := vertical 1 y
  change dualRatio a b*(smoothing _ s / s*gammaRatio _ _ s*(x:ℂ)^(-s))=_
  have rs : dualRatio a b*gammaRatio (1-b) (1-a) s=gammaRatio a b (s+(1-a-b)) := by
    rw [reflected_ratio ha hb,gammaRatio,show a+(s+(1-a-b))=1-b+s by ring,show b+(s+(1-a-b))=1-a+s by ring]
  have qeq : smoothing (1-b+(1-a)-1) s=smoothing (a+b-1) s := by
    rw [show 1-b+(1-a)-1= -(a+b-1) by ring]; simp only [smoothing,neg_sq]
  change _=smoothing _ s/s*gammaRatio a b (s+(1-a-b))*(x:ℂ)^(-s)
  rw [← rs,qeq]; ring

private theorem kernelAt_reg {a b q c s : ℂ} {x : ℝ}
    (hx : 0<x) (s0 : s≠0) (ha : 0<(a+(s+c)).re) (hb : 0<(b+(s+c)).re) :
    DifferentiableAt ℂ (kernelAt q a b c x) s := by
  have g : DifferentiableAt ℂ (fun z ↦ gammaRatio a b (z+c)) s :=
    DifferentiableAt.comp (g:=gammaRatio a b) (f:=fun z : ℂ ↦ z+c) s
      (gammaRatio_regular ha hb).differentiableAt (by fun_prop)
  unfold kernelAt
  apply DifferentiableAt.fun_mul
  · apply DifferentiableAt.fun_mul _ g
    apply DifferentiableAt.fun_div _ (by fun_prop) s0
    unfold smoothing; fun_prop
  · fun_prop (disch := first | left; exact_mod_cast hx.ne' | exact_mod_cast hx.ne')

theorem weight_move_right {a b : ℂ} (q c : ℂ) {x d : ℝ} (hx : 1≤x) (hd : 1≤d)
    (ha : 0<(a+c).re+1) (hb : 0<(b+c).re+1) :
    weightOn q a b c x 1 = weightOn q a b c x d := by
  let F := kernelAt q a b c x
  have reg {s : ℂ} (hs : 1 ≤ s.re) : DifferentiableAt ℂ F s :=
    kernelAt_reg (by linarith) (fun e ↦ by simp [e] at hs; linarith)
      (by simp only [add_re] at *; linarith) (by simp only [add_re] at *; linarith)
  have C (z : ℂ) (h : 0<(z+c).re+1) := gammaR_strip_bound (d:=(z+c).re+1) (e:=(z+c).re+d) h
  obtain ⟨U,hU,au⟩ := C a ha
  obtain ⟨V,hV,bv⟩ := C b hb
  let D := U*V/‖gammaPair a b‖
  let M := (1+16/‖q‖^2)*D*Real.exp (d^2)
  have ray := gaussian_power M 0 2 0 1 zero_lt_one
  have shifted := rectangle_limit F hd 0 (by
    intro X mem
    have hX : 1≤X := by
      rcases mem with e|e
      · exact e ▸ le_rfl
      · exact (Set.mem_singleton_iff.mp e) ▸ hd
    apply continuous_iff_continuousAt.mpr
    intro y
    exact ContinuousAt.comp (g:=F) (f:=vertical X) (reg (by simpa [vertical] using hX)).continuousAt
      (by unfold vertical; fun_prop)) (by
    filter_upwards [ray,eventually_ge_atTop d] with Y near yd
    intro X xx y ey
    let s := vertical X y
    have sr : s.re=X := by simp [s,vertical]
    have si : s.im=y := by simp [s,vertical]
    have Y1 : 1≤Y := hd.trans yd
    have nS : ‖s‖≤2*Y := by
      have H := norm_le_abs_re_add_abs_im s
      rw [sr,si,ey,abs_of_nonneg (by linarith [xx.1])] at H
      linarith [xx.2]
    have gm (z : ℂ) : (z+(s+c)).re=(z+c).re+X := by simp [sr]; ring
    have gr : ‖gammaRatio a b (s+c)‖≤D := by
      rw [gammaRatio,norm_div,gammaPair,norm_mul]
      apply div_le_div_of_nonneg_right _ (norm_nonneg _)
      exact mul_le_mul (au _ (by rw [gm]; linarith [xx.1]) (by rw [gm]; linarith [xx.2]))
        (bv _ (by rw [gm]; linarith [xx.1]) (by rw [gm]; linarith [xx.2])) (norm_nonneg _) (by linarith)
    have xpow : ‖(x:ℂ)^(-s)‖≤1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith : 0<x),neg_re,sr]
      exact Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith [xx.1])
    have ns : 1≤‖s‖ := xx.1.trans (sr ▸ Complex.re_le_norm s)
    have Ysq : Y^2=y^2 := by rw [← ey,sq_abs]
    have gs : ‖smoothing q s‖ ≤ Real.exp (d^2-y^2)*((1+16/‖q‖^2)*Y^2) := by
      apply (smoothing_norm _ _).trans
      apply mul_le_mul _ _ (by positivity) (Real.exp_pos _).le
      · apply Real.exp_le_exp.mpr; rw [si,sr]; exact sub_le_sub_right (pow_le_pow_left₀ (by linarith [xx.1]) xx.2 2) _
      · have sq := pow_le_pow_left₀ (norm_nonneg _) nS 2
        calc
          _ ≤ 1+4*(2*Y)^2/‖q‖^2 := by gcongr
          _ ≤ _ := by
            rw [add_mul,one_mul]
            have eq : 4*(2*Y)^2/‖q‖^2=16/‖q‖^2*Y^2 := by ring
            rw [eq]; linarith [one_le_pow₀ Y1 (n:=2)]
    change ‖smoothing q s/s*gammaRatio a b (s+c)*(x:ℂ)^(-s)‖≤_
    rw [norm_mul,norm_mul,norm_div]
    calc
      _ ≤ (Real.exp (d^2-y^2)*((1+16/‖q‖^2)*Y^2))*D*1 := by
        apply mul_le_mul _ xpow (norm_nonneg _) (by dsimp [D]; positivity)
        exact mul_le_mul ((div_le_self (norm_nonneg _) ns).trans gs) gr (norm_nonneg _) (by positivity)
      _ ≤ M*Y^2*Real.exp (1+0*Y-1*Y^2) := by
        rw [sub_eq_add_neg (d^2),Real.exp_add,← Ysq]
        dsimp [M]
        calc
          _ = ((1+16/‖q‖^2)*D*Real.exp (d^2))*Y^2*Real.exp (-Y^2) := by ring
          _ ≤ _ := by gcongr; linarith
      _ ≤ _ := by simpa only [pow_zero,div_one,one_mul,Ysq] using near) (by
    intro H _
    apply Complex.integral_boundary_rect_eq_zero_of_differentiableOn
    intro s hs
    apply (reg _).differentiableWithinAt
    have b := hs.1
    change s.re ∈ uIcc 1 d at b
    rw [uIcc_of_le hd] at b
    exact b.1)
  have same : (∫ y, F (vertical d y))=(∫ y, F (vertical 1 y)) := by
    apply mul_left_cancel₀ I_ne_zero
    exact sub_eq_zero.mp shifted
  unfold weightOn; rw [show (∫ y, kernelAt q a b c x (vertical d y))=_ from same]
end Levinson.Young

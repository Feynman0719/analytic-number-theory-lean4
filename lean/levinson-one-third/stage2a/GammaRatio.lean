import AuxiliaryCount
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Tactic

noncomputable section
open Complex Filter Set MeasureTheory
open scoped Topology
namespace Levinson.Young

/-- The two unshifted arguments include their opposite imaginary heights. -/
def gammaPair (a b : ℂ) := Gammaℝ a * Gammaℝ b
def gammaRatio (a b s : ℂ) := gammaPair (a+s) (b+s) / gammaPair a b
def dualRatio (a b : ℂ) := gammaPair (1-b) (1-a) / gammaPair a b

theorem pair_ne {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) : gammaPair a b ≠ 0 :=
  mul_ne_zero (Gammaℝ_ne_zero_of_re_pos ha) (Gammaℝ_ne_zero_of_re_pos hb)

theorem gammaRatio_zero {a b : ℂ} (ha : 0<a.re) (hb : 0<b.re) : gammaRatio a b 0 = 1 := by
  simp [gammaRatio,pair_ne ha hb]

theorem reflected_ratio {a b s : ℂ} (ha : a.re<1) (hb : b.re<1) :
    dualRatio a b * gammaRatio (1-b) (1-a) s =
      gammaPair (1-b+s) (1-a+s) / gammaPair a b := by
  unfold dualRatio gammaRatio
  have h := pair_ne (a := 1-b) (b := 1-a) (by simp; linarith) (by simp; linarith)
  by_cases e : gammaPair a b = 0
  · simp [e]
  · field_simp

theorem gammaR_regular {z : ℂ} (hz : 0 < z.re) : AnalyticAt ℂ Gammaℝ z := by
  simpa only [Pi.inv_def,inv_inv] using
    (differentiable_Gammaℝ_inv.analyticAt z).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hz))

theorem gammaRatio_regular {a b s : ℂ} (ha : 0 < (a+s).re) (hb : 0 < (b+s).re) :
    AnalyticAt ℂ (gammaRatio a b) s :=
  (((gammaR_regular ha).comp (analyticAt_const.add analyticAt_id)).mul
    ((gammaR_regular hb).comp (analyticAt_const.add analyticAt_id))).mul analyticAt_const

/-- Complex logarithmic derivative on the whole right half-plane. -/
private theorem gammaR_logDeriv_regular {z : ℂ} (reg : ∀ n : ℕ, z/2 ≠ -(n:ℂ)) :
    logDeriv Gammaℝ z = (digamma (z/2)-log (Real.pi:ℂ))/2 := by
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hp : (Real.pi:ℂ)^(-z/2) ≠ 0 := by simp [cpow_eq_zero_iff,hπ]
  have d := ((hasDerivAt_id' z).neg.div_const 2).const_cpow (c := (Real.pi:ℂ)) (Or.inl hπ)
  change HasDerivAt (fun u : ℂ ↦ (Real.pi:ℂ)^(-u/2)) ((Real.pi:ℂ)^(-z/2)*log (Real.pi:ℂ)*(-1/2)) z at d
  change logDeriv (fun u : ℂ ↦ (Real.pi:ℂ)^(-u/2) * Gamma (u/2)) z = _
  rw [logDeriv_fun_mul (f := fun u : ℂ ↦ (Real.pi:ℂ)^(-u/2)) (g := fun u ↦ Gamma (u/2)) z hp (Gamma_ne_zero reg) d.differentiableAt
    ((differentiableAt_Gamma _ reg).comp z ((hasDerivAt_id' z).div_const 2).differentiableAt),
    ((hasDerivAt_id' z).div_const 2).logDeriv_Gamma reg, logDeriv_apply,d.deriv]
  field_simp [hp]
  ring


theorem gammaR_logDeriv {z : ℂ} (hz : 0<z.re) :
    logDeriv Gammaℝ z = (digamma (z/2)-log (Real.pi:ℂ))/2 :=
  gammaR_logDeriv_regular fun n e ↦ by
    have h := congrArg Complex.re e
    simp at h
    linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem not_pole {z : ℂ} (hz : z.im ≠ 0) (k : ℕ) : z ≠ -(k:ℂ) := fun e ↦ hz (by simp [e])
theorem gammaR_ne_im {z : ℂ} (hi : z.im≠0) : Gammaℝ z ≠ 0 := by
  intro h
  obtain ⟨n,eq⟩ := Gammaℝ_eq_zero_iff.mp h
  exact hi (by simp [eq])
theorem gammaR_regular_im {z : ℂ} (hi : z.im ≠ 0) : AnalyticAt ℂ Gammaℝ z := by
  simpa only [Pi.inv_def,inv_inv] using
    (differentiable_Gammaℝ_inv.analyticAt z).inv (inv_ne_zero (gammaR_ne_im hi))

/-- A vertical sector bound valid even when the gamma arguments move left of zero
under complexification of the height. The recurrence moves into the verified strip. -/
theorem digamma_sector {X : ℝ} (hX : 2 ≤ X) {z : ℂ} (hi : X/2 ≤ |z.im|) (hz : ‖z‖≤10*X) :
    ‖digamma z - (Real.log X:ℂ)‖ ≤ 100 + |Real.eulerMascheroniConstant| := by
  let n := ⌈10*X⌉₊+1
  have lo : 10*X+1 ≤ (n:ℝ) := by dsimp [n]; push_cast; linarith [Nat.le_ceil (10*X)]
  have up : (n:ℝ) ≤ 10*X+2 := by
    dsimp [n]; push_cast
    linarith [Nat.ceil_lt_add_one (show 0≤10*X by linarith)]
  have him : z.im ≠ 0 := fun e ↦ by rw [e,abs_zero] at hi; linarith
  have hr : 1 ≤ (z+(n:ℂ)).re := by
    simp only [add_re,natCast_re]
    linarith [(abs_le.mp (abs_re_le_norm z)).1]
  have bd := Levinson.digamma_block (a:=1) (B:=21) zero_lt_one le_rfl (by norm_num) hX hr
    (by simpa using hi) (by
      have H := norm_add_le z (n:ℂ)
      rw [Complex.norm_natCast] at H
      linarith)
  rw [digamma_apply_add_nat (not_pole him) n] at bd
  have sum : ‖∑ k ∈ Finset.range n, (z+(k:ℂ))⁻¹‖ ≤ 22 := by
    calc
      _ ≤ ∑ k ∈ Finset.range n, ‖(z+(k:ℂ))⁻¹‖ := norm_sum_le .. 
      _ ≤ ∑ _ ∈ Finset.range n, (X/2)⁻¹ := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_inv]
        exact inv_anti₀ (by linarith) (hi.trans (by simpa using abs_im_le_norm (z+(k:ℂ))))
      _ ≤ _ := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← div_eq_mul_inv]
        rw [div_le_iff₀ (by linarith : 0<X/2)]
        linarith
  let S := ∑ k ∈ Finset.range n, (z+(k:ℂ))⁻¹
  have tri := norm_sub_le (digamma z + S - (Real.log X:ℂ)) S
  rw [show digamma z+S-(Real.log X:ℂ)-S=digamma z-(Real.log X:ℂ) by ring] at tri
  change ‖digamma z+S-(Real.log X:ℂ)‖ ≤ _ at bd
  change ‖S‖≤22 at sum
  linarith

theorem gamma_norm_le_real {z : ℂ} (hz : 0<z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz,Real.Gamma_eq_integral hz]
  apply (norm_integral_le_integral_norm ..).trans_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul,Complex.norm_of_nonneg (Real.exp_pos _).le,Complex.norm_cpow_eq_rpow_re_of_pos hx]
  simp

private theorem gammaR_sector {T : ℝ} (hT : 2≤T) {z : ℂ}
    (hi : T/2 ≤ |(z/2).im|) (hz : ‖z/2‖ ≤ 10*T) :
    ‖logDeriv Gammaℝ z-(Real.log T:ℂ)/2‖ ≤ 100+|Real.eulerMascheroniConstant|+‖log (Real.pi:ℂ)‖ := by
  have ne : (z/2).im ≠ 0 := fun e ↦ by rw [e,abs_zero] at hi; linarith
  rw [gammaR_logDeriv_regular (not_pole ne),← sub_div,
    show digamma (z/2)-log (Real.pi:ℂ)-(Real.log T:ℂ)=
      (digamma (z/2)-(Real.log T:ℂ))-log (Real.pi:ℂ) by ring,norm_div,Complex.norm_ofNat]
  linarith [norm_sub_le (digamma (z/2)-(Real.log T:ℂ)) (log (Real.pi:ℂ)),digamma_sector hT hi hz,
    abs_nonneg Real.eulerMascheroniConstant,norm_nonneg (log (Real.pi:ℂ))]

/-- Transport Γ_R(z+s)/Γ_R(z) along the segment. Centering its logarithmic
derivative at (log T)/2 keeps the bound exponential only in |s|, including
for nonreal s and nonreal perturbations of the height. -/
theorem gamma_transport {T : ℝ} (hT : 2≤T) (z s : ℂ)
    (sector : ∀ x ∈ Icc (0:ℝ) 1, let w := (z+x*s)/2
      T/2 ≤ |w.im| ∧ ‖w‖ ≤ 10*T) :
    ‖Gammaℝ (z+s)/Gammaℝ z‖ ≤ T^(s.re/2) *
      Real.exp ((100+|Real.eulerMascheroniConstant|+‖log (Real.pi:ℂ)‖)*‖s‖) := by
  let L : ℂ := (Real.log T:ℂ)/2
  let C := 100+|Real.eulerMascheroniConstant|+‖log (Real.pi:ℂ)‖
  let w := fun x : ℝ ↦ z+x*s
  let f := fun x : ℝ ↦ Gammaℝ (w x)/Gammaℝ z*Complex.exp (-(x:ℂ)*s*L)
  let df := fun x : ℝ ↦ (logDeriv Gammaℝ (w x)-L)*s*f x
  have im (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : (w x).im≠0 := fun eq ↦ by
    have hh := (sector x hx).1
    change T/2 ≤ |((w x)/2).im| at hh
    rw [div_ofNat_im,eq,zero_div,abs_zero] at hh; linarith
  have nz : Gammaℝ z ≠ 0 := gammaR_ne_im (by simpa [w] using im 0 (by simp))
  have der (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : HasDerivAt f (df x) x := by
    have dw : HasDerivAt w s x := by simpa [w] using ((Complex.ofRealCLM.hasDerivAt (x:=x)).mul_const s).const_add z
    have dg := (gammaR_regular_im (im x hx)).differentiableAt.hasDerivAt.scomp x dw
    have de := ((((Complex.ofRealCLM.hasDerivAt (x:=x)).neg.mul_const s).mul_const L).cexp)
    have prod := (dg.div_const (Gammaℝ z)).mul de
    change HasDerivAt f _ x at prod
    apply prod.congr_deriv
    dsimp [df,f,logDeriv_apply,smul_eq_mul]
    field_simp [gammaR_ne_im (im x hx),nz]
    ring
  have est := norm_le_gronwallBound_of_norm_deriv_right_le (f' := df) (δ:=1) (K:=C*‖s‖) (ε:=0)
    (fun x hx ↦ (der x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (der x (Ico_subset_Icc_self hx)).hasDerivWithinAt)
    (by simp [f,w,nz]) (fun x hx ↦ by
      obtain ⟨hi,hz⟩ := sector x (Ico_subset_Icc_self hx)
      dsimp only [df]; rw [norm_mul,norm_mul,add_zero]
      gcongr
      exact gammaR_sector hT hi hz) 1 (show (1:ℝ) ∈ Icc 0 1 by simp)
  simp only [f,w,Complex.ofReal_one,one_mul,neg_one_mul,gronwallBound_ε0,sub_zero,mul_one,norm_mul,
    Complex.norm_exp] at est
  have ee : (-s*L).re= -(Real.log T*(s.re/2)) := by simp [L,Complex.mul_re]; ring
  rw [ee,Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)] at est
  rw [Real.rpow_def_of_pos (by linarith : 0<T)]
  simpa only [mul_comm (Real.exp (C*‖s‖))] using est

def heightRatio (a b s z : ℂ) := gammaRatio (a+z*I) (b-z*I) s

private theorem perturbed_sector {T : ℝ} (hT : 2≤T) {a d s : ℂ} (ia : 2*T ≤ |a.im|)
    (na : ‖a‖ ≤ 6*T) (nd : ‖d‖ ≤ T/2) (ns : ‖s‖ ≤ T/2) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    T/2 ≤ |((a+d+x*s)/2).im| ∧ ‖(a+d+x*s)/2‖ ≤ 10*T := by
  have nx : ‖(x:ℂ)*s‖ ≤ T/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]
    exact (mul_le_of_le_one_left (norm_nonneg s) hx.2).trans ns
  have ed := (abs_im_le_norm d).trans nd
  have es := (abs_im_le_norm ((x:ℂ)*s)).trans nx
  have eq : a.im=(a+d+x*s).im-d.im-((x:ℂ)*s).im := by simp; ring
  have h := abs_sub (a+d+x*s).im d.im
  have h' := abs_sub ((a+d+x*s).im-d.im) ((x:ℂ)*s).im
  rw [← eq] at h'
  constructor
  · rw [div_ofNat_im,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
  · rw [norm_div,Complex.norm_ofNat]
    linarith [norm_add_le a d,norm_add_le (a+d) ((x:ℂ)*s)]

/-- Cauchy in the complexified real height. Choosing T comparable to t gives
one full inverse power of t per derivative on the central Mellin segment. -/
theorem heightRatio_derivative {T : ℝ} (hT : 2≤T) {a b s : ℂ}
    (ia : 2*T ≤ |a.im|) (ib : 2*T ≤ |b.im|) (na : ‖a‖≤6*T) (nb : ‖b‖≤6*T)
    (ns : ‖s‖≤T/2) (j : ℕ) :
    ‖iteratedDeriv j (heightRatio a b s) 0‖ ≤ j.factorial *
      (T^(s.re/2)*Real.exp ((100+|Real.eulerMascheroniConstant|+‖log (Real.pi:ℂ)‖)*‖s‖))^2 /
      (T/2)^j := by
  have rad : 0<T/2 := by linarith
  have sector {v : ℂ} (iv : 2*T ≤ |v.im|) (nv : ‖v‖≤6*T) {d : ℂ} (nd : ‖d‖≤T/2) :=
    perturbed_sector hT iv nv nd ns
  have nz {v d : ℂ} (iv : 2*T ≤ |v.im|) (nv : ‖v‖≤6*T) (nd : ‖d‖≤T/2) :
      (v+d).im≠0 ∧ (v+d+s).im≠0 := by
    have n0 := (sector iv nv nd 0 (by simp)).1
    have n1 := (sector iv nv nd 1 (by simp)).1
    simp only [Complex.ofReal_zero,zero_mul,add_zero,Complex.ofReal_one,one_mul,div_ofNat_im] at n0 n1
    constructor <;> intro eq
    · rw [eq,zero_div,abs_zero] at n0; linarith
    · rw [eq,zero_div,abs_zero] at n1; linarith
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j rad
  · apply DifferentiableOn.diffContOnCl
    rw [closure_ball (0:ℂ) (ne_of_gt rad)]
    intro z hz
    have ud : ‖z*I‖≤T/2 := by simpa [Metric.mem_closedBall,dist_eq_norm] using hz
    have vd : ‖-(z*I)‖≤T/2 := by simpa using ud
    obtain ⟨a0,a1⟩ := nz ia na ud
    obtain ⟨b0,b1⟩ := nz ib nb vd
    rw [← sub_eq_add_neg] at b0 b1
    apply DifferentiableAt.differentiableWithinAt
    unfold heightRatio gammaRatio gammaPair
    have A : DifferentiableAt ℂ (fun w : ℂ ↦ a+w*I) z := by fun_prop
    have B : DifferentiableAt ℂ (fun w : ℂ ↦ b-w*I) z := by fun_prop
    have A' := A.add_const s
    have B' := B.add_const s
    have da : DifferentiableAt ℂ (fun w : ℂ ↦ Gammaℝ (a+w*I+s)) z :=
      DifferentiableAt.comp (g:=Gammaℝ) z (gammaR_regular_im (z:=a+z*I+s) a1).differentiableAt A'
    have db : DifferentiableAt ℂ (fun w : ℂ ↦ Gammaℝ (b-w*I+s)) z :=
      DifferentiableAt.comp (g:=Gammaℝ) z (gammaR_regular_im (z:=b-z*I+s) b1).differentiableAt B'
    have ea : DifferentiableAt ℂ (fun w : ℂ ↦ Gammaℝ (a+w*I)) z :=
      DifferentiableAt.comp (g:=Gammaℝ) z (gammaR_regular_im (z:=a+z*I) a0).differentiableAt A
    have eb : DifferentiableAt ℂ (fun w : ℂ ↦ Gammaℝ (b-w*I)) z :=
      DifferentiableAt.comp (g:=Gammaℝ) z (gammaR_regular_im (z:=b-z*I) b0).differentiableAt B
    exact (da.fun_mul db).fun_div (ea.fun_mul eb) (mul_ne_zero (gammaR_ne_im a0) (gammaR_ne_im b0))
  · intro z hz
    have ud : ‖z*I‖ ≤ T/2 := by simpa [Metric.mem_sphere,dist_eq_norm] using (le_of_eq hz : dist z 0 ≤ T/2)
    have vd : ‖-(z*I)‖≤T/2 := by simpa using ud
    have h1 := gamma_transport hT _ s (sector ia na ud)
    have h2 := gamma_transport hT _ s (sector ib nb vd)
    rw [← sub_eq_add_neg] at h2
    simpa only [heightRatio,gammaRatio,gammaPair,mul_div_mul_comm,norm_mul,pow_two] using
      mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)

theorem iterated_restriction {f : ℂ → ℂ} {t : ℝ} (hf : AnalyticAt ℂ f (t:ℂ)) (j : ℕ) :
    iteratedDeriv j (fun y : ℝ ↦ f y) t = iteratedDeriv j f (t:ℂ) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ']
    apply Eq.trans _ (ih hf.deriv)
    apply Filter.EventuallyEq.iteratedDeriv_eq
    filter_upwards [Complex.continuous_ofReal.continuousAt.preimage_mem_nhds hf.eventually_analyticAt] with y hy
    exact hy.differentiableAt.hasDerivAt.comp_ofReal.deriv

theorem height_regular {a b s : ℂ} {t : ℝ} (ha : 0<a.re) (hb : 0<b.re)
    (has : 0<(a+s).re) (hbs : 0<(b+s).re) :
    AnalyticAt ℂ (heightRatio a b s) (t:ℂ) := by
  have A : AnalyticAt ℂ (fun z : ℂ ↦ a+z*I) (t:ℂ) := by fun_prop
  have B : AnalyticAt ℂ (fun z : ℂ ↦ b-z*I) (t:ℂ) := by fun_prop
  have A₀ : 0<(a+(t:ℂ)*I).re := by simpa using ha
  have B₀ : 0<(b-(t:ℂ)*I).re := by simpa using hb
  have A₁ : 0<(a+(t:ℂ)*I+s).re := by simpa using has
  have B₁ : 0<(b-(t:ℂ)*I+s).re := by simpa using hbs
  have na := AnalyticAt.comp (f:=fun z : ℂ ↦ a+z*I+s) (g:=Gammaℝ) (gammaR_regular A₁) (A.add analyticAt_const)
  have nb := AnalyticAt.comp (f:=fun z : ℂ ↦ b-z*I+s) (g:=Gammaℝ) (gammaR_regular B₁) (B.add analyticAt_const)
  have da := AnalyticAt.comp (f:=fun z : ℂ ↦ a+z*I) (g:=Gammaℝ) (gammaR_regular A₀) A
  have db := AnalyticAt.comp (f:=fun z : ℂ ↦ b-z*I) (g:=Gammaℝ) (gammaR_regular B₀) B
  exact (na.mul nb).div (da.mul db) (pair_ne A₀ B₀)

/-- Actual ordinary real height derivatives at arbitrary centers. -/
theorem real_height_derivative {T t : ℝ} (hT : 2≤T) {a b s : ℂ}
    (ha : 0<a.re) (hb : 0<b.re) (has : 0<(a+s).re) (hbs : 0<(b+s).re)
    (ia : 2*T ≤ |(a+t*I).im|) (ib : 2*T ≤ |(b-t*I).im|)
    (na : ‖a+t*I‖≤6*T) (nb : ‖b-t*I‖≤6*T) (ns : ‖s‖≤T/2) (j : ℕ) :
    ‖iteratedDeriv j (fun y : ℝ ↦ heightRatio a b s y) t‖ ≤ j.factorial *
      (T^(s.re/2)*Real.exp ((100+|Real.eulerMascheroniConstant|+‖log (Real.pi:ℂ)‖)*‖s‖))^2 /
      (T/2)^j := by
  rw [iterated_restriction (height_regular ha hb has hbs)]
  have eq : (fun z : ℂ ↦ heightRatio a b s (t+z))=heightRatio (a+t*I) (b-t*I) s := by
    ext z
    unfold heightRatio
    congr 1 <;> ring
  have bd := heightRatio_derivative hT ia ib na nb ns j
  rw [← eq,iteratedDeriv_comp_const_add] at bd
  simpa only [add_zero] using bd
end Levinson.Young

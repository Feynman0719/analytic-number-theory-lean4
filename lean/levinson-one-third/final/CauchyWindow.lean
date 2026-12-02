import ShiftedMoment
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open Complex Set MeasureTheory Metric
namespace Levinson.Young

abbrev unitPoint := circleMap 0 1

def circleWeight (d : ℂ) (t : ℝ) : ℂ := (1+d/unitPoint t)/(2*Real.pi:ℂ)

def angular (d : ℂ) (f : ℝ → ℂ) : ℂ :=
  ∫ t : ℝ in 0..2*Real.pi, circleWeight d t * f t

@[fun_prop] theorem circleWeight_cont (d : ℂ) : Continuous (circleWeight d) :=
  (continuous_const.add (continuous_const.div (continuous_circleMap ..)
    fun _ ↦ circleMap_ne_center one_ne_zero)).div_const _

theorem angular_cauchy {f : ℂ → ℂ} (d : ℂ) (h : DifferentiableOn ℂ f (closedBall 0 1)) :
    angular d (fun t ↦ f (unitPoint t)) = f 0 + d*deriv f 0 := by
  have dg : DifferentiableOn ℂ (fun z ↦ (z+d)*f z) (closedBall 0 1) :=
    (differentiable_id.add_const d).differentiableOn.mul h
  have df := h.differentiableAt (closedBall_mem_nhds _ zero_lt_one)
  have val := (((hasDerivAt_id (0:ℂ)).add_const d).mul df.hasDerivAt).deriv
  have c := dg.deriv_eq_smul_circleIntegral zero_lt_one
  simp only [Algebra.smul_def,Algebra.algebraMap_self_apply, zero_add,id_eq,one_mul] at val c
  change deriv (fun z ↦ (z+d)*f z) 0 = _ at val
  rw [val] at c
  have p : (2*Real.pi*I:ℂ) ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero
  apply (mul_left_cancel₀ p)
  rw [←c]
  unfold angular circleIntegral
  rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr; intro t _
  simp only [circleWeight,deriv_circleMap,smul_eq_mul,sub_zero]
  field_simp [circleMap_ne_center (c:=0) (θ:=t) one_ne_zero, Real.pi_ne_zero]

theorem angular_mul_const (d c : ℂ) (f : ℝ → ℂ) :
    angular d (fun t ↦ f t*c) = angular d f*c := by
  unfold angular; rw [←intervalIntegral.integral_mul_const]; simp only [mul_assoc]

theorem angular_const_mul (d c : ℂ) (f : ℝ → ℂ) :
    angular d (fun t ↦ c*f t) = c*angular d f := by
  simpa only [mul_comm c] using angular_mul_const d c f

theorem angular_const (d c : ℂ) : angular d (fun _ ↦ c)=c := by
  simpa using angular_cauchy (f:=fun _ ↦ c) d (differentiableOn_const _)

theorem angular_sub (d : ℂ) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) :
    angular d (fun t ↦ f t-g t) = angular d f-angular d g := by
  unfold angular
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub (((circleWeight_cont d).mul hf).intervalIntegrable ..)
    (((circleWeight_cont d).mul hg).intervalIntegrable ..)

theorem angular_integral (d : ℂ) (a b : ℝ) {f : ℝ → ℝ → ℂ}
    (hf : Continuous f.uncurry) :
    angular d (fun z ↦ ∫ t : ℝ in a..b, f z t) = ∫ t : ℝ in a..b, angular d (fun z ↦ f z t) := by
  unfold angular
  simp_rw [←intervalIntegral.integral_const_mul]
  apply intervalIntegral_intervalIntegral_swap
  have cont : Continuous (Function.uncurry (fun z t ↦ circleWeight d z*f z t)) :=
    ((circleWeight_cont d).comp continuous_fst).mul hf
  exact (cont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
    (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem angular_norm (d : ℂ) {E : ℝ} {f : ℝ → ℂ} (h : ∀ t, ‖f t‖≤E) :
    ‖angular d f‖ ≤ (1+‖d‖)*E := by
  have pp : 0 < 2*Real.pi := by positivity
  have nn (t : ℝ) : ‖circleWeight d t‖ ≤ (1+‖d‖)/(2*Real.pi) := by
    unfold circleWeight
    rw [norm_div, norm_mul]
    simp only [Complex.norm_ofNat,Complex.norm_real,Real.norm_eq_abs,abs_of_pos Real.pi_pos]
    apply div_le_div_of_nonneg_right _ pp.le
    simpa [norm_div,norm_circleMap_zero] using norm_add_le (1:ℂ) (d/unitPoint t)
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=(1+‖d‖)/(2*Real.pi)*E)
    (fun t _ ↦ (norm_mul ..).le.trans (mul_le_mul (nn t) (h t) (norm_nonneg _) (by positivity)))).trans_eq
  rw [sub_zero,abs_of_pos pp]; field_simp

theorem angular_cont_param {S : Type*} [TopologicalSpace S] [FirstCountableTopology S]
    (d : ℂ) {f : S → ℝ → ℂ} (cf : Continuous f.uncurry) :
    Continuous (fun s ↦ angular d (f s)) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (((circleWeight_cont d).comp continuous_snd).mul cf) _ _

def angularPair (d : ℂ) (f : ℝ → ℝ → ℂ) := angular d (fun s ↦ angular d (f s))

theorem angularPair_const_mul (d c : ℂ) (f : ℝ → ℝ → ℂ) :
    angularPair d (fun s t ↦ c*f s t) = c*angularPair d f := by
  unfold angularPair
  simp_rw [angular_const_mul]

theorem angularPair_const (d c : ℂ) : angularPair d (fun _ _ ↦ c)=c := by
  simp [angularPair,angular_const]

theorem angularPair_product (d : ℂ) (f g : ℝ → ℂ) :
    angularPair d (fun s t ↦ f s*g t) = angular d f*angular d g := by
  unfold angularPair; simp_rw [angular_const_mul,angular_mul_const]

theorem angularPair_integral (d : ℂ) (a b : ℝ) {f : ℝ → ℝ → ℝ → ℂ}
    (cf : Continuous (fun p : (ℝ×ℝ)×ℝ ↦ f p.1.1 p.1.2 p.2)) :
    angularPair d (fun x y ↦ ∫ t : ℝ in a..b, f x y t) =
      ∫ t : ℝ in a..b, angularPair d (fun x y ↦ f x y t) := by
  unfold angularPair
  have swap (x : ℝ) := angular_integral d a b (f:=f x)
    (cf.comp (f:=fun p : ℝ×ℝ ↦ ((x,p.1),p.2)) (by fun_prop))
  simp_rw [swap]
  apply angular_integral
  apply angular_cont_param
  exact cf.comp (f:=fun p : (ℝ×ℝ)×ℝ ↦ ((p.1.1,p.2),p.1.2)) (by fun_prop)

theorem angular_add_const (d c : ℂ) {f : ℝ → ℂ} (cf : Continuous f) :
    angular d (fun t ↦ c+f t)=c+angular d f := by
  have h := angular_sub (f:=f) (g:=fun _ ↦ -c) d cf continuous_const
  simpa only [sub_neg_eq_add,angular_const,add_comm c] using h

theorem angularPair_add_const (d c : ℂ) {f : ℝ → ℝ → ℂ} (cf : Continuous f.uncurry) :
    angularPair d (fun s t ↦ c+f s t)=c+angularPair d f := by
  unfold angularPair
  have h (s : ℝ) := angular_add_const (f:=f s) d c (cf.comp (f:=fun t ↦ (s,t)) (by fun_prop))
  simp_rw [h]
  exact angular_add_const d c (angular_cont_param d cf)

theorem angularPair_error (d : ℂ) {E : ℝ} {f g : ℝ → ℝ → ℂ}
    (cf : Continuous f.uncurry) (cg : Continuous g.uncurry)
    (h : ∀ s t, ‖f s t-g s t‖≤E) :
    ‖angularPair d f-angularPair d g‖≤(1+‖d‖)*((1+‖d‖)*E) := by
  unfold angularPair
  rw [←angular_sub d (angular_cont_param d cf) (angular_cont_param d cg)]
  apply angular_norm
  intro s
  rw [←angular_sub (f:=f s) (g:=g s) d (cf.comp (f:=fun t ↦ (s,t)) (by fun_prop)) (cg.comp (f:=fun t ↦ (s,t)) (by fun_prop))]
  exact angular_norm d (h s)

end Levinson.Young

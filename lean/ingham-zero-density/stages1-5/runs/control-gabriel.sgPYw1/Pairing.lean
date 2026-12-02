import IntegralFamily
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Complex Filter MeasureTheory Set HadamardThreeLines
open scoped Topology ENNReal
namespace Gabriel
def moment (f : ℂ → ℂ) (z : ℂ) (H V p : ℝ) := ∫ t in H..V, ‖f (shift z t)‖^p
theorem slice_cont {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f half) {z : ℂ} (hz : 0<z.re) :
    Continuous (fun t => f (shift z t)) := by
  apply continuous_iff_continuousAt.mpr; intro t
  exact (hf.differentiableAt (open_half.mem_nhds (show shift z t∈half by change 0<(shift z t).re; simpa))).continuousAt.comp
    (by unfold shift;fun_prop)
private theorem compactLp {g : ℝ → ℝ} (hg : Continuous g) {H V : ℝ} (hv : H≤V) (p : ℝ≥0∞) :
    MemLp g p (volume.restrict (Ioc H V)) := by
  obtain ⟨v,_,h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv) hg.norm.continuousOn
  apply MemLp.of_bound hg.aestronglyMeasurable ‖g v‖
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  exact h ⟨ht.1.le,ht.2⟩

def pair (f : ℂ → ℂ) (a : ℝ → ℂ) (r : ℝ → ℝ) (l d H V : ℝ) (z : ℂ) :=
  ∫ t in H..V, integrand f a (Real.log ∘ r) l d z t

private theorem exp_size {r l d : ℝ} (hr : 0<r) (z : ℂ) :
    ‖cexp (((l:ℂ)*z+d)*(Real.log r:ℂ))‖ = r^(l*z.re+d) := by
  rw [norm_exp,Real.rpow_def_of_pos hr]; congr 1; simp [mul_re]; ring
private theorem pair_edge {f : ℂ → ℂ} {a : ℝ → ℂ} {r : ℝ → ℝ} (hf : DifferentiableOn ℂ f half)
    (ha : ∀ t, ‖a t‖≤1) (cr : Continuous r) (hr : ∀ t, 0<r t)
    {z : ℂ} (hz : 0<z.re) {c p l d H V : ℝ} (hc : 0<c) (hc' : c<1) (hv : H≤V)
    (he : l*z.re+d=p*(1-c)) :
    ‖pair f a r l d H V z‖ ≤ (moment f z H V (1/c))^c*(∫ t in H..V,(r t)^p)^(1-c) := by
  let U := fun t => ‖f (shift z t)‖
  let W := fun t => r t^(p*(1-c))
  have cu : Continuous U := (slice_cont hf hz).norm
  have cw : Continuous W := cr.rpow_const fun t => Or.inl (hr t).ne'
  have hpq : (1/c).HolderConjugate (1/(1-c)) := by
    rw [Real.holderConjugate_iff]; constructor
    · exact (one_lt_div hc).mpr (by linarith)
    · simp
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume.restrict (Ioc H V)) hpq
    (f:=U) (g:=W) (Eventually.of_forall fun t => norm_nonneg _)
    (Eventually.of_forall fun t => Real.rpow_nonneg (hr t).le _)
    (compactLp cu hv _) (compactLp cw hv _)
  apply (intervalIntegral.norm_integral_le_integral_norm hv).trans
  -- A pointwise integrable majorant also bounds a potentially nonintegrable set integral.
  simp only [moment,intervalIntegral.integral_of_le hv]
  calc
    _ ≤ ∫ t in Ioc H V, U t*W t := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        ((cu.mul cw).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      apply Eventually.of_forall; intro t
      simp only [integrand,norm_mul,Function.comp_apply,exp_size (hr t),he]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (norm_nonneg _) (ha t)) (Real.rpow_nonneg (hr t).le _)
    _ ≤ _ := by
      have eq (t : ℝ) : W t^(1/(1-c)) = r t^p := by
        rw [show W t=r t^(p*(1-c)) from rfl,← Real.rpow_mul (hr t).le]; congr 1; field_simp
      simpa only [eq,one_div_one_div,U] using hh

/-- A bounded strip pairing with a real affine exponent. Boundary hypotheses are
uniform in the imaginary translation of the original finite interval. -/
theorem pair_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f half)
    {a : ℝ → ℂ} {r : ℝ → ℝ} (ca : Continuous a) (ha : ∀ t,‖a t‖≤1)
    (cr : Continuous r) (hr : ∀ t,0<r t) {A B x H V l d p c₀ c₁ L R : ℝ}
    (hA : 0<A) (hAB : A<B) (hx : x∈Icc A B) (hv : H≤V)
    (h₀ : 0<c₀) (h₀' : c₀<1) (h₁ : 0<c₁) (h₁' : c₁<1)
    (eq₀ : l*A+d=p*(1-c₀)) (eq₁ : l*B+d=p*(1-c₁))
    (bounded : ∃ M : ℝ, ∀ z : ℂ, z.re∈Icc A B → ‖f z‖≤M)
    (left : ∀ z : ℂ, z.re=A → (moment f z H V (1/c₀))^c₀≤L)
    (right : ∀ z : ℂ, z.re=B → (moment f z H V (1/c₁))^c₁≤R) :
    ‖pair f a r l d H V (x:ℂ)‖ ≤
      (L*(∫ t in H..V,r t^p)^(1-c₀))^(1-(x-A)/(B-A)) *
      (R*(∫ t in H..V,r t^p)^(1-c₁))^((x-A)/(B-A)) := by
  let J := pair f a r l d H V
  have df {z : ℂ} (hz : 0<z.re) : DifferentiableAt ℂ J z :=
    family_diff hf ca (cr.log fun t => (hr t).ne') _ _ _ _ hz
  have strip : DiffContOnCl ℂ J (verticalStrip A B) := by
    constructor
    · exact fun z hz => (df (hA.trans hz.1)).differentiableWithinAt
    · intro z hz
      rw [verticalStrip,closure_preimage_re,closure_Ioo hAB.ne] at hz
      exact (df (hA.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := bounded
  obtain ⟨t,_,ht⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv) (cr.log fun t => (hr t).ne').abs.continuousOn
  let D := (|l| *(|A|+|B|)+|d|)* |Real.log (r t)|
  have bdd : BddAbove ((norm ∘ J) '' verticalClosedStrip A B) := by
    use M*Real.exp D* |V-H|
    rintro _ ⟨z,hz,rfl⟩
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro y hy
    rw [uIoc_of_le hv] at hy
    have fbd := hM (shift z y) (by rwa [shift_re])
    have hy' := ht (show y∈Icc H V from ⟨hy.1.le,hy.2⟩)
    have zbd : |z.re| ≤ |A|+|B| := by
      have hz' : z.re∈Icc A B := hz
      rw [abs_le]; constructor <;> linarith [hz'.1,hz'.2,le_abs_self B,neg_abs_le A,abs_nonneg A,abs_nonneg B]
    have ebd : (l*z.re+d)*Real.log (r y) ≤ D := by
      apply (le_abs_self _).trans; rw [abs_mul]
      apply mul_le_mul _ hy' (abs_nonneg _) (by positivity)
      exact (abs_add_le ..).trans (by rw [abs_mul]; gcongr)
    simp only [integrand,Function.comp_apply,norm_mul,norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
      add_re,mul_zero,add_im,mul_im,add_zero]
    exact mul_le_mul ((mul_le_of_le_one_right (norm_nonneg _) (ha y)).trans fbd) (Real.exp_le_exp.mpr ebd)
      (Real.exp_pos _).le ( (norm_nonneg _).trans fbd )
  have posI : 0 ≤ ∫ t in H..V,r t^p := intervalIntegral.integral_nonneg_of_forall hv fun t => Real.rpow_nonneg (hr t).le _
  apply norm_le_interp_of_mem_verticalClosedStrip' (f:=J) hAB (show (x:ℂ)∈verticalClosedStrip A B from hx) strip bdd
  · intro z hz
    have eq : z.re=A := hz
    exact (pair_edge hf ha cr hr (eq ▸ hA) h₀ h₀' hv (eq ▸ eq₀)).trans
      (mul_le_mul_of_nonneg_right (left z eq) (Real.rpow_nonneg posI _))
  · intro z hz
    have eq : z.re=B := hz
    exact (pair_edge hf ha cr hr (eq ▸ hA.trans hAB) h₁ h₁' hv (eq ▸ eq₁)).trans
      (mul_le_mul_of_nonneg_right (right z eq) (Real.rpow_nonneg posI _))
#print axioms compactLp
#print axioms exp_size
#print axioms pair_edge
end Gabriel

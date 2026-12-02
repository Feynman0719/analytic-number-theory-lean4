import ConjugateCount
noncomputable section
set_option autoImplicit false
open Complex Set Filter Ingham
open scoped Topology ComplexConjugate
namespace ShortPrimes

private theorem completed_order {p : ℂ} (h : p.im≠0) :
    analyticOrderAt riemannZeta p=analyticOrderAt completedRiemannZeta p := by
  have p0 : p≠0 := by intro e; apply h; simp [e]
  have p1 : p≠1 := by intro e; apply h; simp [e]
  have n : Gammaℝ p≠0 := by
    intro hz
    obtain ⟨m,e⟩ := Gammaℝ_eq_zero_iff.mp hz
    apply h; simp [e]
  have eq : riemannZeta =ᶠ[𝓝 p] completedRiemannZeta * (fun z => (Gammaℝ z)⁻¹) := by
    filter_upwards [eventually_ne_nhds p0] with z nz
    simp [riemannZeta_def_of_ne_zero nz,div_eq_mul_inv]
  have ac : AnalyticAt ℂ completedRiemannZeta p := by
    apply DifferentiableOn.analyticAt (s := {0,1}ᶜ) _ _
    · intro z hz
      simp only [mem_compl_iff,mem_insert_iff,mem_singleton_iff,not_or] at hz
      exact (differentiableAt_completedZeta hz.1 hz.2).differentiableWithinAt
    · exact (Set.Finite.isClosed (Set.toFinite ({0,1}:Set ℂ))).isOpen_compl.mem_nhds (by simp [p0,p1])
  have ai := differentiable_Gammaℝ_inv.analyticAt p
  rw [analyticOrderAt_congr eq,analyticOrderAt_mul ac ai,ai.analyticOrderAt_eq_zero.mpr (inv_ne_zero n),add_zero]

theorem zeta_multiplicity_reflect {p : ℂ} (h : p.im≠0) :
    analyticOrderNatAt riemannZeta (1-p)=analyticOrderNatAt riemannZeta p := by
  have q : (1-p).im≠0 := by simp [h]
  let g := fun z : ℂ => 1-z
  have d : HasDerivAt g (-1) p := by simpa [g] using (hasDerivAt_id p).const_sub 1
  have a : AnalyticAt ℂ g p := analyticAt_const.sub analyticAt_id
  have sym : completedRiemannZeta ∘ g=completedRiemannZeta := funext completedRiemannZeta_one_sub
  have id := analyticOrderAt_comp_of_deriv_ne_zero (f:=completedRiemannZeta) a (by rw [d.deriv]; norm_num)
  rw [sym] at id
  unfold analyticOrderNatAt
  rw [completed_order q,completed_order h,id]

theorem lower_half_count {U : ℝ} (S : Finset ℂ)
    (mem : ∀ p ∈ S, riemannZeta p=0 ∧ p.re≤1/2 ∧ 0<p.im ∧ p.im≤U) :
    (∑ p ∈ S,(analyticOrderNatAt riemannZeta p:ℝ)) ≤ zeroCount (1/2) U := by
  classical
  let f := fun p : ℂ => conj (1-p)
  have inj : Function.Injective f := by intro p q e; exact sub_right_inj.mp ((starRingEnd ℂ).injective e)
  have iz (p : ℂ) (hp : p∈S) : riemannZeta (1-p)=0 := by
    obtain ⟨z,_,hi,_⟩ := mem p hp
    rw [riemannZeta_one_sub,z,mul_zero]
    · intro n e; simp [e] at hi
    · intro e; simp [e] at hi
  have q := (zeroCount_le_iff (1/2) U _).mp le_rfl (S.image f) (by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_,r,i,u⟩ := mem p hp
    change riemannZeta (conj (1-p))=0 ∧ _ 
    rw [riemannZeta_conj,iz p hp,map_zero]
    simp only [f,Complex.conj_re,Complex.conj_im,sub_re,sub_im,one_im,one_re,zero_sub,neg_neg,true_and]
    exact ⟨by linarith,i,u⟩)
  rw [Finset.sum_image inj.injOn] at q
  apply le_trans _ q
  apply le_of_eq; apply Finset.sum_congr rfl; intro p hp
  change _ = ((analyticOrderNatAt riemannZeta (conj (1-p)) : ℕ):ℝ)
  rw [zeta_multiplicity_conj (iz p hp),zeta_multiplicity_reflect (mem p hp).2.2.1.ne']

theorem bounded_height_mass (V : ℝ) :
    Tendsto (fun x : ℝ => ∑ p ∈ (stripZeros_finite V).toFinset,
      (analyticOrderNatAt riemannZeta p:ℝ)*x^(p.re-1)) atTop (𝓝 0) := by
  have h (p : ℂ) (hp : p∈(stripZeros_finite V).toFinset) :
      Tendsto (fun x : ℝ => (analyticOrderNatAt riemannZeta p:ℝ)*x^(p.re-1)) atTop (𝓝 0) := by
    have r : p.re<1 := lt_of_not_ge fun a => riemannZeta_ne_zero_of_one_le_re a ((stripZeros_finite V).mem_toFinset.mp hp).2.2.2
    simpa [neg_sub] using (tendsto_rpow_neg_atTop (sub_pos.mpr r)).const_mul (analyticOrderNatAt riemannZeta p:ℝ)
  simpa using tendsto_finsetSum (stripZeros_finite V).toFinset h
end ShortPrimes

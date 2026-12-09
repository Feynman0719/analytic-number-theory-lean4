import ResidueCalculus
open Complex Filter Set
open scoped Topology
namespace OneSided
noncomputable section
variable (d : Nat.Primes) (q : ℕ) [NeZero q]
private theorem regular_one_real (hd : 2<d.val) (hc : d.val.Coprime q) :
    ((regularSum d q 1).re:ℂ) = regularSum d q 1 := by
  have hn : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have real_series (x : ℝ) : ∃ R : ℝ, (R:ℂ) = LSeries (fun n ↦ (weight d q n:ℂ)) x := by
    refine ⟨∑' n : ℕ, if n=0 then 0 else weight d q n/(n:ℝ)^x,?_⟩
    rw [Complex.ofReal_tsum]; apply tsum_congr; intro n
    by_cases h : n=0
    · simp [h]
    · simp [h,LSeries.term_of_ne_zero,Complex.ofReal_cpow (Nat.cast_nonneg _)]
  have E (x : ℝ) (hx : 1<x) : ((regularSum d q x).re:ℂ) = regularSum d q x := by
    obtain ⟨R,hR⟩ := real_series x
    rw [weight_series_regular d hd hc (by exact hx)] at hR
    have eq : regularSum d q x = ((q.totient*R - 1/(x-1):ℝ):ℂ) := by
      push_cast
      have H := congrArg (fun t : ℂ ↦ (q.totient:ℂ)*t) hR
      simp only [← mul_assoc,mul_inv_cancel₀ hn,one_mul] at H
      linear_combination -H
    rw [eq,ofReal_re]
  have ht : Tendsto (fun x : ℝ ↦ regularSum d q x) (𝓝[>] 1) (𝓝 (regularSum d q 1)) :=
    ((regular_analytic_one d q).continuousAt.tendsto.comp continuous_ofReal.continuousAt).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique_of_eventuallyEq (continuous_ofReal.continuousAt.tendsto.comp
    (continuous_re.continuousAt.tendsto.comp ht)) ht (show ∀ᶠ (x : ℝ) in 𝓝[>] (1:ℝ), ((regularSum d q x).re:ℂ) = regularSum d q x from (show ∀ᶠ (x : ℝ) in 𝓝[>] (1:ℝ), 1<x from self_mem_nhdsWithin).mono fun x hx ↦ E x hx)

def regularQuot (z : ℂ) := (regularSum d q z-1)/z
def primeContinuation (z : ℂ) := dslope (regularQuot d q) 1 z / q.totient

theorem isPolar_primeRemainder (hd : 2<d.val) (hc : d.val.Coprime q) :
    IsPolar (fun v ↦ primeRemainder d q (Real.exp v)) (primeResidue d q) := by
  have hφ : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  refine ⟨rem_measurable d q,rem_growth d q,primeContinuation d q,?_,?_⟩
  · intro z hz
    have z0 : z ≠ 0 := fun e ↦ by norm_num [e] at hz
    have z1 : z ≠ 1 := fun e ↦ by norm_num [e] at hz
    rw [transform_far d q hz,weight_series_regular d hd hc (by linarith : 1<z.re),
      primeContinuation,dslope_of_ne _ z1,slope_def_field,regularQuot,regularQuot,div_one,primeConstant]
    push_cast; rw [regular_one_real d q hd hc]
    field_simp [hφ,z0,sub_ne_zero.mpr z1,sub_ne_zero.mpr z1.symm]; ring
  · intro a ha
    have a0 : a ≠ 0 := fun e ↦ by simp [e] at ha
    by_cases a1 : a=1
    · subst a
      have H : AnalyticAt ℂ (regularQuot d q) 1 := ((regular_analytic_one d q).sub analyticAt_const).div analyticAt_id one_ne_zero
      have A : AnalyticAt ℂ (primeContinuation d q) 1 := (H.dslope 1).div analyticAt_const hφ
      simpa [primeResidue] using PrincipalPart.of_analytic A
    have PP := PrincipalPart.sum (a := a) Finset.univ (fun (χ : DirichletCharacter ℂ q) _ ↦
      (principal_log (QuadTwistFinal.quadTwist χ d.val) a).sub (principal_log χ a))
    change PrincipalPart (regularSum d q) a _ at PP
    have R : (∑ χ : DirichletCharacter ℂ q, ((zeroOrder (QuadTwistFinal.quadTwist χ d.val) a:ℂ)-zeroOrder χ a)) =
        -residueNumerator d q a := by simp [residueNumerator,Finset.sum_sub_distrib]
    rw [R] at PP
    have k : AnalyticAt ℂ (fun z : ℂ ↦ 1/z) a := analyticAt_const.div analyticAt_id a0
    have A := ((PP.sub (PrincipalPart.of_analytic (analyticAt_const (v := (1:ℂ))))).mul_analytic k).sub
      (PrincipalPart.of_analytic (analyticAt_const (v := regularQuot d q 1)))
    have k' : AnalyticAt ℂ (fun z : ℂ ↦ (1/(z-1))/q.totient) a :=
      (analyticAt_const.div (analyticAt_id.sub analyticAt_const) (sub_ne_zero.mpr a1)).div analyticAt_const hφ
    obtain ⟨g,hg,he⟩ := A.mul_analytic k'
    refine ⟨g,hg,?_⟩
    filter_upwards [he,mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds a1)] with z e z1
    rw [primeContinuation,dslope_of_ne _ z1,slope_def_field]
    unfold regularQuot primeResidue
    convert e using 1
    · dsimp [regularQuot]; ring
    · simp only [sub_zero,div_eq_mul_inv,mul_inv_rev,show 1-a = -(a-1) by ring,inv_neg];ring
end
end OneSided

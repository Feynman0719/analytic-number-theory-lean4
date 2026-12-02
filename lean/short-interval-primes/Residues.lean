import Perron

noncomputable section
set_option autoImplicit false
open Complex Set Filter
open scoped Topology BigOperators
namespace ShortPrimes

theorem pole_residue {x y : ℝ} (hx : 0<x) (hy : 0<y) :
    residue (fun s => -(weight x y s)*logDeriv riemannZeta s) 1 = (y:ℂ)-x := by
  have A : AnalyticAt ℂ riemannZeta₁ 1 := differentiable_riemannZeta₁.analyticAt _
  have hn : riemannZeta₁ 1 ≠ 0 := by rw [riemannZeta₁_one]; norm_num
  have eq : riemannZeta =ᶠ[𝓝[≠] (1:ℂ)] (fun s => (s-1)⁻¹ * riemannZeta₁ s) :=
    eventually_nhdsWithin_of_forall fun _ h => riemannZeta_eq_inv_sub_mul h
  have hm := (((analyticAt_id.sub analyticAt_const).meromorphicAt.inv).mul A.meromorphicAt).congr eq.symm
  have ord : meromorphicOrderAt riemannZeta 1 = ((-1 : ℤ) : WithTop ℤ) :=
    (meromorphicOrderAt_eq_int_iff hm).2 ⟨riemannZeta₁,A,hn,by filter_upwards [eq] with s hs; simpa using hs⟩
  have H := tendsto_mul_self_of_sub_principal_isBigO_one
    (logDeriv_sub_principal_isBigO_one_of_meromorphicOrderAt hm ord)
  have W : ContinuousAt (fun s => -(weight x y s)) 1 :=
    (((continuousAt_const_cpow (by exact_mod_cast hy.ne')).sub
      (continuousAt_const_cpow (by exact_mod_cast hx.ne'))).div continuousAt_id one_ne_zero).neg
  apply residue_eq_of_tendsto
  simpa [weight, mul_left_comm] using (W.tendsto.mono_left nhdsWithin_le_nhds).mul H

theorem residue_sum {x y : ℝ} (hx : 0<x) (hy : 0<y) (U : ℝ) :
    let F := fun s => -(weight x y s)*logDeriv riemannZeta s
    residue F 1 + ∑ p ∈ (stripZeros_finite U).toFinset, residue F p =
      (y:ℂ)-x-zeroTerm x y U := by
  dsimp only
  rw [pole_residue hx hy, sub_eq_add_neg ((y:ℂ)-x), zeroTerm, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  have hz := ((stripZeros_finite U).mem_toFinset.mp hp).2.2.2
  have hn : p≠0 := by intro he; subst p; rw [riemannZeta_zero] at hz; norm_num at hz
  simpa using zero_residue hz hn hx hy

/-- Open quantitative goal. U is chosen before either real endpoint. -/
def TruncatedExplicitFormula : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, 2≤T → ∃ U ∈ Icc T (2*T),
    (∀ p : ℂ, 0≤p.re → p.re≤1 → riemannZeta p=0 → |p.im|≠U) ∧
    ∀ x h : ℝ, T≤x → 0<h → h≤x →
    ‖((Chebyshev.psi (x+h)-Chebyshev.psi x : ℝ):ℂ) -
      ((h:ℂ)-zeroTerm x (x+h) U)‖ ≤
      C * (x*(Real.log (x*T))^2/T + (Real.log x)^2)
end ShortPrimes

import PrimeTransform
import Mathlib.Analysis.Calculus.DSlope
open Complex Filter Set
open scoped Topology
namespace OneSided
noncomputable section
variable {F G : ℂ → ℂ} {r t a : ℂ}
theorem PrincipalPart.of_analytic (h : AnalyticAt ℂ F a) : PrincipalPart F a 0 :=
  ⟨F,h,by simp⟩
theorem PrincipalPart.sub (h : PrincipalPart F a r) (k : PrincipalPart G a t) :
    PrincipalPart (fun z ↦ F z-G z) a (r-t) := by
  obtain ⟨f,hf,he⟩ := h; obtain ⟨g,hg,hh⟩ := k
  exact ⟨_,hf.sub hg,by filter_upwards [he,hh] with z e e'; dsimp; rw [e,e'];ring⟩
theorem PrincipalPart.add (h : PrincipalPart F a r) (k : PrincipalPart G a t) :
    PrincipalPart (fun z ↦ F z+G z) a (r+t) := by
  obtain ⟨f,hf,he⟩ := h; obtain ⟨g,hg,hh⟩ := k
  exact ⟨_,hf.add hg,by filter_upwards [he,hh] with z e e'; dsimp; rw [e,e'];ring⟩
theorem PrincipalPart.mul_analytic (h : PrincipalPart F a r) (k : AnalyticAt ℂ G a) :
    PrincipalPart (fun z ↦ F z*G z) a (r*G a) := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨fun z ↦ f z*G z + r*dslope G a z,(hf.mul k).add (analyticAt_const.mul (k.dslope _)),?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with z e hz
  rw [e,dslope_of_ne _ hz,slope_def_field];ring
theorem PrincipalPart.sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} {R : ι → ℂ}
    (h : ∀ i ∈ S, PrincipalPart (f i) a (R i)) :
    PrincipalPart (fun z ↦ ∑ i ∈ S,f i z) a (∑ i ∈ S,R i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (PrincipalPart.of_analytic (a := a) (analyticAt_const (v := (0:ℂ))))
  | insert i S hi ih =>
    simpa [Finset.sum_insert hi] using (h i (by simp)).add (ih (fun j hj ↦ h j (by simp [hj])))

theorem principal_log {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (a : ℂ) :
    PrincipalPart (logDeriv (entireL χ)) a (zeroOrder χ a) := by
  have hd z := (entireL_diff χ).differentiableOn.analyticOnNhd isOpen_univ z trivial
  have hn : analyticOrderAt (entireL χ) a ≠ ⊤ := fun e ↦ entireL_ne_one_point χ
    (congrFun ((AnalyticOnNhd.analyticOrderAt_eq_top_iff_eq_zero a hd).mp e) 1)
  obtain ⟨g,hg,hg0,he⟩ := (hd a).analyticOrderAt_ne_top.mp hn
  simp only [smul_eq_mul] at he
  refine ⟨logDeriv g,hg.deriv.div hg hg0,?_⟩
  filter_upwards [(logDeriv_congr_nhds he).filter_mono nhdsWithin_le_nhds,
    hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    (hg.continuousAt.eventually_ne hg0).filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z ez gz gn za
  rw [ez,logDeriv_fun_mul (f := fun z : ℂ ↦ (z-a)^_) z (pow_ne_zero _ (sub_ne_zero.mpr za)) gn
    (by fun_prop) gz.differentiableAt,logDeriv_fun_pow (by fun_prop)]
  simp [logDeriv_apply,zeroOrder,div_eq_mul_inv]

theorem regular_analytic_one (d : Nat.Primes) (q : ℕ) [NeZero q] : AnalyticAt ℂ (regularSum d q) 1 := by
  have H {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) : AnalyticAt ℂ (logDeriv (entireL χ)) 1 := by
    have h := (entireL_diff χ).differentiableOn.analyticOnNhd isOpen_univ 1 trivial
    exact h.deriv.div h (entireL_ne_one_point χ)
  unfold regularSum
  fun_prop (disch := apply H)

end
end OneSided

import ZeroWeights
import Mathlib.Analysis.Calculus.Deriv.Star
noncomputable section
set_option autoImplicit false
open Complex Set Ingham
open scoped ComplexConjugate
namespace ShortPrimes

theorem zeta_multiplicity_conj {p : ℂ} (z : riemannZeta p=0) :
    analyticOrderNatAt riemannZeta (conj p) = analyticOrderNatAt riemannZeta p := by
  have conjF (n : ℕ) : conj ∘ iteratedDeriv n riemannZeta ∘ conj = iteratedDeriv n riemannZeta := by
    induction n with
    | zero => ext s : 1; simp [Function.comp_def,riemannZeta_conj]
    | succ n ih =>
      rw [iteratedDeriv_succ,← deriv_conj_conj,ih]
  have eq (n : ℕ) : iteratedDeriv n riemannZeta (conj p) = conj (iteratedDeriv n riemannZeta p) := by
    simpa [Function.comp] using (congrFun (conjF n) (conj p)).symm
  have z' : riemannZeta (conj p)=0 := by simp [riemannZeta_conj,z]
  have an (v : ℂ) (h : riemannZeta v=0) := analyticOn_riemannZeta v (show v≠1 from fun e => riemannZeta_one_ne_zero (e ▸ h))
  have old := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (an p z)).mp (multiplicity_spec z).2.symm
  have id : analyticOrderAt riemannZeta (conj p) = (analyticOrderNatAt riemannZeta p:ℕ∞) := by
    apply (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero (an (conj p) z')).mpr
    refine ⟨fun n hn => ?_,?_⟩
    · simp [eq n,old.1 n hn]
    · simpa [eq] using old.2
  exact_mod_cast ((multiplicity_spec z').2.trans id)

/-- Upper and lower half-strip have exactly equal weighted masses; the real
axis is excluded from both counts. -/
theorem lower_mass_eq_upper (a U : ℝ) (f : ℝ → ℝ) :
    let P := (zeroRegion_finite a U).toFinset
    let M := P.image (fun p => conj p)
    (∑ p ∈ M, (analyticOrderNatAt riemannZeta p:ℝ)*f p.re) =
      ∑ p ∈ P, (analyticOrderNatAt riemannZeta p:ℝ)*f p.re := by
  classical
  dsimp only
  rw [Finset.sum_image ((starRingEnd ℂ).injective.injOn)]
  apply Finset.sum_congr rfl
  intro p hp
  rw [zeta_multiplicity_conj ((zeroRegion_finite a U).mem_toFinset.mp hp).1,Complex.conj_re]

end ShortPrimes

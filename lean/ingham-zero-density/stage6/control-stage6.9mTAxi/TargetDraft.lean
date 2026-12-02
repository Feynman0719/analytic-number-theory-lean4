import Closure

set_option autoImplicit false
open scoped BigOperators

theorem control_ingham_density :
    ∃ C : ℝ, 0 < C ∧
      ∀ σ T : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 2 ≤ T →
      ∀ S : Finset ℂ,
        (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧
          0 < ρ.im ∧ ρ.im ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (3 * (1 - σ) / (2 - σ)) * (Real.log T) ^ 5 := by
  obtain ⟨C,hC,H⟩ := InghamFinish.density_log_five
  refine ⟨C,hC,?_⟩
  intro σ T hσ hs hT
  exact (Ingham.zeroCount_le_iff ..).mp (H σ T hσ hs hT)

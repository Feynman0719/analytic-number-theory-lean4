import TargetDraft
set_option autoImplicit false
open scoped BigOperators

namespace InghamFinish
theorem referenceSignature :
    ∃ C : ℝ, 0 < C ∧
      ∀ σ T : ℝ, (1 / 2 : ℝ) ≤ σ → σ ≤ 1 → 2 ≤ T →
      ∀ S : Finset ℂ,
        (∀ ρ ∈ S, riemannZeta ρ = 0 ∧ σ ≤ ρ.re ∧
          0 < ρ.im ∧ ρ.im ≤ T) →
        (∑ ρ ∈ S, (analyticOrderNatAt riemannZeta ρ : ℝ)) ≤
          C * T ^ (3 * (1 - σ) / (2 - σ)) * (Real.log T) ^ 5 := _root_.control_ingham_density

open Lean Elab Command in
run_cmd liftTermElabM do
  let actual ← getConstInfo ``control_ingham_density
  let reference ← getConstInfo ``referenceSignature
  unless actual.type == reference.type do
    throwError "Elaborated signature differs from the original target"
  logInfo "Original and final Lean expressions are structurally identical"

end InghamFinish

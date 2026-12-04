import FourierResult
import Malko
open Real MeasureTheory
noncomputable section
namespace SplineGap
private theorem K_upper : K ≤ 1.001 := by
  have hT : 0 ≤ T := integral_nonneg (fun _ => le_max_right _ _)
  rw [K,F_at_zero]
  unfold fZero
  linarith
private theorem M_upper : M ≤ 0.782 := certifiedMass.2.trans (by norm_num [massHigh])

theorem witnessMargin {x : ℝ} (hx : X ≤ x) :
    1.0808 < M * log (c*log x/2) -
    (0.208162+0.961629+0.001918+0.000002+0.000001*(M+K)) := by
  exact margin certifiedMass.1 M_upper K_upper (largeLog hx)

theorem primeInterval (rh : RiemannHypothesis) (source : MalkoInput) (data : FiniteData)
    {x : ℝ} (hx : 4 ≤ x) : ∃ p : ℕ, p.Prime ∧ x < p ∧
      (p:ℝ) ≤ x + (8510511196544499/10^16)*sqrt x*log x :=
  transferFromBounds certifiedMass.1 M_upper K_upper
    ((div_lt_iff₀ certifiedK.2).mp strictQuotient).le data (analyticTransfer source) rh hx
end SplineGap

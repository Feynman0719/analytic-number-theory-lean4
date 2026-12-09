import QuadTwistThetaMean
import QuadTwistL2Tail

open MeasureTheory Set Finset

namespace QuadTwist

/-- Both theta envelopes use the same pointwise constant, even for different bounded coefficients. -/
theorem sum_sq_signedTheta_tail (j : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ (0:ℝ), ∀ (s : ℤ) (T : ℝ), 0 < T → ∀ α β : ℕ → ℂ,
      (∀ n, ‖α n‖ ≤ 1) → (∀ n, ‖β n‖ ≤ 1) →
      ∑ v ∈ Ioc 0 ⌊T^2⌋₊,
        (∫ u in Set.Ioi T⁻¹, (‖signedTheta j s α v u‖ + ‖signedTheta j s β v u‖)/u)^2 ≤
        4*C/η^2*T^(2+2*η) := by
  obtain ⟨C,hC,H⟩ := sum_sq_thetaSeries_jacobiSym_le j hη
  refine ⟨C,hC,fun s T hT α β hα hβ ↦ ?_⟩
  apply QuadTwistL2Tail.sum_sq_thetaTailIntegral_le _ hη hC hT
    (fun v u ↦ ‖signedTheta j s α v u‖) (fun v u ↦ ‖signedTheta j s β v u‖)
    (fun _ _ _ _ ↦ norm_nonneg _) (fun _ _ _ _ ↦ norm_nonneg _)
    (fun v _ ↦ integrableOn_signedTheta j s α hα v (inv_pos.mpr hT))
    (fun v _ ↦ integrableOn_signedTheta j s β hβ v (inv_pos.mpr hT))
    (fun u hu ↦ H s T u hT hu α hα) (fun u hu ↦ H s T u hT hu β hβ)

end QuadTwist

#print axioms QuadTwist.norm_sum_jacobiSym_le
#print axioms QuadTwist.sum_sq_thetaSeries_jacobiSym_le
#print axioms QuadTwist.integrableOn_norm_thetaSeries_div
#print axioms QuadTwist.sum_sq_signedTheta_tail

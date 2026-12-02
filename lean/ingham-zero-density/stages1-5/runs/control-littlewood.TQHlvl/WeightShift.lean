import Actual
noncomputable section
set_option autoImplicit false
open scoped BigOperators Topology
namespace Ingham

/-- Exact cost of moving the left side; uses the multiplicity count from stage 2. -/
theorem weight_shift (σ T e : ℝ) :
    (∑ p ∈ (zeroRegion_finite σ T).toFinset, (p.re-(σ-e))*(analyticOrderNatAt riemannZeta p : ℝ)) =
    (∑ p ∈ (zeroRegion_finite σ T).toFinset, (p.re-σ)*(analyticOrderNatAt riemannZeta p : ℝ)) +
      e * zeroCount σ T := by
  simp only [zeroCount, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring
end Ingham

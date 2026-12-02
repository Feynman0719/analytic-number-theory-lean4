import RemainingZeros
noncomputable section
set_option autoImplicit false
open Filter
open scoped Topology
namespace ShortPrimes

/-- Exact proposition of the archived TargetDraft, including the prime gaps. -/
def TrackATarget : Prop :=
    (∀ θ : ℝ, 5/8 < θ → Tendsto
      (fun x : ℝ => (Chebyshev.psi (x+x^θ)-Chebyshev.psi x)/x^θ) atTop (𝓝 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime (n+1) : ℝ) - (Nat.nth Nat.Prime n : ℝ)
        ≤ C * (Nat.nth Nat.Prime n : ℝ)^(5/8+ε))

/-- The height supplied by the verified short-interval reduction. -/
def inghamHeight (b : ℝ) (lo : 5/8<b) (hi : b<1) : ℝ→ℝ :=
  (short_interval_iff_high_zeros lo hi).choose_spec.choose

theorem inghamHeight_scale {b : ℝ} (lo : 5/8<b) (hi : b<1) :
    ∃ a : ℝ, 1-b<a ∧ a<3/8 ∧ ∀ᶠ x in atTop, x^a ≤ inghamHeight b lo hi x ∧ inghamHeight b lo hi x≤2*x^a := by
  have H := (short_interval_iff_high_zeros lo hi).choose_spec.choose_spec
  exact ⟨_,H.1,H.2.1,H.2.2.1⟩

/-- A necessary and sufficient statement purely about high-real-part zeta
zeros, at the constructed heights, for both conjuncts of Track A. -/
theorem track_a_iff_high_zeros : TrackATarget ↔
    ∀ (b : ℝ) (lo : 5/8<b) (hi : b<1), Tendsto (fun x : ℝ =>
      highZeroTerm x (x+x^b) (inghamHeight b lo hi x)/((x^b:ℝ):ℂ)) atTop (𝓝 0) := by
  constructor
  · intro target b lo hi
    exact ((short_interval_iff_high_zeros lo hi).choose_spec.choose_spec.2.2.2).mp (target.1 b lo)
  · intro high
    have short (b : ℝ) (lo : 5/8<b) (hi : b<1) :=
      ((short_interval_iff_high_zeros lo hi).choose_spec.choose_spec.2.2.2).mpr (high b lo hi)
    refine ⟨fun b lo => ?_,gap_from_short_intervals short⟩
    by_cases hi : b<1
    · exact short b lo hi
    · exact long_intervals (le_of_not_gt hi)
end ShortPrimes

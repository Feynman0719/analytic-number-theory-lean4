import TrackARegion
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Prime.Nth
set_option autoImplicit false
open Filter
open scoped Topology
theorem control_ingham_short_primes :
    (∀ θ : ℝ, 5/8 < θ → Tendsto
      (fun x : ℝ => (Chebyshev.psi (x+x^θ)-Chebyshev.psi x)/x^θ) atTop (𝓝 1)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (Nat.nth Nat.Prime (n+1) : ℝ) - (Nat.nth Nat.Prime n : ℝ)
        ≤ C * (Nat.nth Nat.Prime n : ℝ)^(5/8+ε)) := ShortPrimes.track_a

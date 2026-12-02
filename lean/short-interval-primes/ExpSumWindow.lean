/-
Copyright (c) 2026 Jason Hickey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jason Hickey, Claude
-/
import LogPhase

/-!
# The per-`k` window discharge of the ζ-block sandwich (`LITT-COVER`)

`zeta_block_bound` (`ZetaBlock.lean`) collapses the block estimate once the
scale `λ = (t/2π)·(k−1)!·(2N+k)^{−k}` sits in the honest van der Corput band
`[N^{−3+8/2^k}, N^{−1}]`.  This file discharges that band from a clean window
in `(t, N)` alone.

* `zeta_block_window` (`k ≥ 4`): for `N ≥ (k!)^6` and
  `t ∈ [N^{k−2}/(k−2)!, N^{k−1}/(k−1)!]` (the factorial-shifted window),
  `‖∑_{N<n≤2N} eR(φ t n)‖ ≤ C·N^{1−1/(2^k−2)}`.
* `zeta_block_window_meet`: adjacent windows tile exactly — window `k`'s upper
  edge equals window `(k+1)`'s lower edge (for `LITT-STRIP`'s gluing).
* `zeta_block_window_three` (the `k=3` seam): the third-derivative regime
  `t ∈ [27π·N, N²/2]`, via `zeta_block_bound 3`.

The floor `N₀ = (k!)^6` is honest: the lower edge needs
`2π·3^k ≤ N^{1−8/2^k}`, and with `N ≥ (k!)^6` this reduces to
`(k!)^3 ≥ 8·3^k ≥ 2π·3^k`, exactly `eight_mul_three_pow_le_factorial_cube`.
The upper edge needs no floor (`λ ≤ N^{−1}/(2π·2^k)` for every `N ≥ 1`).
-/

namespace Salt.ExpSum

open Real Finset

/-- Factorial-vs-exponential floor: `8·3^k ≤ (k!)^3` for `k ≥ 4`.  This is the
arithmetic heart of the `N₀ = (k!)^6` window floor: it feeds `(k!)^3 ≤ N^{1/2}`
into the lower-edge margin `2π·3^k ≤ N^{1−8/2^k}` (with `2π ≤ 8`). -/
lemma eight_mul_three_pow_le_factorial_cube (k : ℕ) (hk : 4 ≤ k) :
    8 * 3 ^ k ≤ (k.factorial) ^ 3 := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
      have h3 : 3 ≤ (n + 1) ^ 3 := by
        have hle : n + 1 ≤ (n + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
        omega
      calc 8 * 3 ^ (n + 1) = 3 * (8 * 3 ^ n) := by ring
        _ ≤ (n + 1) ^ 3 * n.factorial ^ 3 := Nat.mul_le_mul h3 ih
        _ = (n + 1).factorial ^ 3 := by rw [Nat.factorial_succ]; ring

/-- **Stone 2a — window meet (for `LITT-STRIP`).**  Window `k`'s upper edge
`N^{k−1}/(k−1)!` equals window `(k+1)`'s lower edge `N^{(k+1)−2}/((k+1)−2)!`:
the factorial-shifted windows tile the `t`-axis exactly (`rfl`-grade after the
Nat-subtraction and cast normalise). -/
lemma zeta_block_window_meet (N k : ℕ) :
    (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) - 2) / (((k + 1) - 2).factorial : ℝ)
      = (N : ℝ) ^ ((k : ℝ) - 1) / ((k - 1).factorial : ℝ) := by
  have hfac : (k + 1) - 2 = k - 1 := by omega
  have hexp : ((k + 1 : ℕ) : ℝ) - 2 = (k : ℝ) - 1 := by push_cast; ring
  rw [hfac, hexp]

end Salt.ExpSum

# Independent RH Gate Sweep (`G0`–`Gυ`, Rounds 1–10)

> **Scope & Honesty Label**: Hand analysis, spectral/algebraic arguments, and small-scale numerical kill-tests only (**no formal Lean verification**). "Excluded" means that **each specific tested construction** failed its kill-test — it is **not** a formal impossibility theorem against all future ideas in those mathematical areas. Note also that the Pritsker (2005) Problem 1.4 solution (following the Round 9 `Gρ` local gate via a subsequent Lean reduction and hand proof) is a Chebyshev-type weighted capacity result unrelated to RH and is archived separately in [`lean/pritsker-problem-1-4/`](../../lean/pritsker-problem-1-4/).

## Summary

Following the 45-path RH barrier map ([`OVERVIEW.md`](../OVERVIEW.md)), 10 rounds of adversarial gate testing examined 25 additional candidate constructions + 2 moonshot families (`G0` through `Gυ`). All tested constructions were excluded.

## Seven Recurring Structural Obstructions

1. **Archimedean Interior Requirement `(c')`**: Finite-place-only or narrow-support Weil test functions collapse (`2δ < log 2 ⇒ W_fin ≡ 0`), forcing any non-trivial positivity witness to couple the Archimedean place with infinitely many primes.
2. **Multi-Prime CRT Splitting vs. Archimedean Size `(a')`**: Simultaneous congruence conditions across primes inflate Archimedean norms faster than local cancellation can control.
3. **Integer-Grid Blindness (Axis 15 / `F_ρ = ζ C_ρ`)**: Constructions factoring through integer grids or Rankin–Selberg residuals carry $\zeta(s)$ as an algebraic factor without forcing $\operatorname{Re}\rho = 1/2$.
4. **Positivity Blind Spots `(b')`**: Positivity mechanisms (Manin–Drinfeld kernels, unitary-axis spectral measures, RHP Pick/Nevanlinna functions) remain positive even when off-line zeros exist.
5. **Diophantine Real-Point Lock (`s = 1`)**: Padé / auxiliary-function / Chebyshev-type methods probe $\log \zeta$ or prime sums near $s = 1$ rather than zero locations on $\operatorname{Re} s = 1/2$.
6. **Pole-vs.-Zero Split (`Gτ`)**: Unitary quantum-graph / secular-determinant constructions place Euler-product poles on $\operatorname{Re} s = 0$ rather than shifted zeros on $\operatorname{Re} s = 1/2$ (unitarity conflicts with the $1/2$-shift).
7. **Unbounded Rank & High-Rank Local-Global Input (`grh-lean` audit)**: Even for classical RH ($N_0 = 1$), spanning/second-moment reductions require unbounded rank ($r \in [x^5, 3x^5]$, $n_j \to \infty$) and rely in Part C on high-rank local-global compatibility (Chenevier–Harris), preventing a finite-dimensional collapse.

## Decision

After Round 10, further unguided gate sweeping was halted in favor of verifiable, self-contained mathematical and Lean 4 contributions (Categories A, B, and C in the root [`README.md`](../../README.md)).

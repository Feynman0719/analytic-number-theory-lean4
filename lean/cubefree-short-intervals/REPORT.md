# Short-Interval Cubefree Integers in Lean 4

## Main Theorems

All theorems below are proved unconditionally in Lean 4.36.0 (`-DautoImplicit=false -DwarningAsError=true`, zero `sorry`, zero custom axioms, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, and independently cross-checked via `lean4export` + `nanoda_bin v0.4.32`: **52,293 / 47,482 declarations, 0 errors**).

1. **Exact All-$x \ge 2$ Characterization** (`OptimalCubefree.lean`: `Cubefree.cubefree_short_interval_iff`):
   For every real constant $C$, the following two conditions are equivalent:
   - For all real $x \ge 2$, there exists a natural number $n$ with $x < n \le x + C x^{1/7}\log x$ such that $p^3 \nmid n$ for every prime $p$.
   - $C \ge \dfrac{1}{2^{1/7}\log 2} = 1.3066830388\ldots$

   *(Note: Necessity is determined at the small-$x$ endpoint $x = 2$, where the first candidate integer is $3$. Sufficiency includes the boundary constant $C = (2^{1/7}\log 2)^{-1}$.)*

2. **Large-$x$ Threshold Improvements** (`ImprovedCubefree.lean`, `TailCases.lean`):
   - `Cubefree.Improved.one_from_200`: $C = 1$ for $\log x \ge 200$ (tightening $\log x \ge 2300$ in Kumchev et al. Theorem 4).
   - `Cubefree.Improved.half_from_675`: $C = 1/2$ for $\log x \ge 675$ (tightening $\log x \ge 75000$ in Kumchev et al. Theorem 4).
   - `Cubefree.Improved.third_above_million`: $C = 33/100$ for $\log x \ge 10^6$.

## Proof Structure (Intermediate Range)

- Substituting $Y = x^{1/7}$, $h = pY$, and $M = zY$ (with integer $p > 0$), the four-point spacing inequality yields a linear coefficient in $Y$ and a cubic upper bound $350\,p^3 z^{11}$, avoiding any numerical approximation of $\exp$.
- Cell boundaries $\mathrm{edge}(i) = (4 + (i \bmod 4))\,2^{\lfloor i/4 \rfloor - 2}$ are bracketed by integer seventh-root bounds $L^7 \le \mathrm{edge}(i)$ and $\mathrm{edge}(j) \le U^7$ with $2p^7 \le \lfloor i/4 \rfloor^7$.
- Large primes are covered in steps $z \mapsto z + \lfloor z/25 \rfloor$ using the minimum of two-point, three-point, and four-point spacing upper bounds, rounded up in units of $Y/10^6$ and verified inside Lean's kernel via `decide` (with no external lookup tables).
- Index range $764 \le i \le 3752$ covers $[2^{191}, 2^{938}]$, overlapping the $\log x \ge 650$ asymptotic tail ($938\log 2 > 650$).

## Key Modules & Reproduction

- `ScaledShell.lean`, `FourScore.lean`, `BaseCert.lean`, `TrialCert.lean`: integer sieve budgets for prime-cube multiples.
- `CompactSieve.lean`, `GridGlue.lean`, `CellGlue.lean`, `GlueRange.lean`: gluing sieve cells across $[2, \infty)$.
- `OptimalCubefree.lean`, `ImprovedCubefree.lean`, `TailCases.lean`: final theorems.
- **Reproduce**: From the repository root, run `python3 scripts/verify_all.py cubefree-short-intervals` (verification logs are also uploaded as GitHub Actions CI artifacts).

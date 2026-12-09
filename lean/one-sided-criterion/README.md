# One-Sided Prime-Sum Criterion & Nonvanishing Twist Prime (`VERIFIED #52, #56`)

- **Headline Declarations**:
  - `QuadTwistPrimeExist.exists_prime_quadTwist_ne_zero` (`#52`, Layer 1 unconditional)
  - `OneSided.LFunction_ne_zero_of_primeRemainder_le` (`#56`, **conditional reduction theorem**: 1 explicit hypothesis argument `hbound`, 0 hypothesis structures)
- **Toolchain**: Lean `4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Axioms**: `{propext, Classical.choice, Quot.sound}` only.

## Statement Summary
1. **`exists_prime_quadTwist_ne_zero` (`#52`)**: For every $N \ge 1$, invertible $a \in \mathbb{Z}/N\mathbb{Z}$, $H \ge 0$, and $\beta > 1/2$, there exists a prime $d > 2$ with $d \equiv a \pmod N$ such that for all $\xi \bmod N$ and all $\rho \in \mathbb{C}$ with $\Re\rho \ge \beta$ and $|\Im\rho| \le H$, $L(\rho, \xi \cdot (\cdot \mid d)) \ne 0$.
2. **`LFunction_ne_zero_of_primeRemainder_le` (`#56`, conditional reduction)**: For any $q \ge 1$, invertible $a \in \mathbb{Z}/q\mathbb{Z}$, and $\beta > 1/2$, **assuming** that for **every** prime $d > 2$ with $d \equiv a \pmod q$, $R_q(d, x) \le x^{\beta - 1}$ for all sufficiently large $x$ (threshold may depend on $d$), it follows that $L(\rho, \psi) \ne 0$ for all $\psi \bmod q$ and all $\rho \ne 1$ with $\Re\rho > \beta$.

> **Scope & Calibration**:
> - Built in Lean 4.36.0 without importing `lsernau/grh-lean` (zero line-by-line code copying; definitions and proof architecture follow the `grh-lean` `OneSidedCriterion` / `PrimeError` / `PolarLandau` design).
> - **Conditional theorem (`#56`)**: The one-sided power bound `hbound` is an explicit hypothesis (known under GRH, unproved unconditionally; not an RH/qRH bottleneck resolution).
> - Removes the `8 ∣ q` and `d ≡ 7 (mod 8)` restrictions of `grh-lean`'s `entireL_ne_zero_of_primeError_le` (via `jacobiSym` weighting and `#52`), and `#52` is non-constructive (by contradiction, no size bound on `d`).

## Modules (11 files)
- **#52 (`QuadTwistPrimeExist`)**: `QuadTwistPrimeExist.lean` (imports `QuadTwistFinal` from `../quadratic-twist-density/`)
- **#56 (`OneSidedCriterion`)**: `LandauMoments.lean`, `LandauContinuation.lean`, `LandauLemma.lean`, `PrimeErrorData.lean`, `PrimeDirichlet.lean`, `PrimeLaplace.lean`, `PrimeTransform.lean`, `ResidueCalculus.lean`, `PrimeErrorPolar.lean`, `OneSidedCriterion.lean`

## Verification Receipt
- **Lean 4.36.0**: `-DautoImplicit=false -DwarningAsError=true`, 0 warnings/errors, static scan 0 forbidden keywords.
- **Independent Kernel (`nanoda_bin v0.4.32`, `num_threads=1`)**:
  - `#52`: `76,242` declarations, 0 errors (export SHA-256 `3dcfa16e4d92205291c4d74240ab35e6fe2f882723ad61f1dd0940ddcb84d536`).
  - `#56`: `76,622` declarations, 0 errors (export SHA-256 `796546f865266dff39e9c52fa5b9d81965d33baf172c5151b99f32f3862c980b`).
- **Audit**: `제안=Gemini · 계산=GPT · 중간=Gemini · 최종=Claude` (Claude signature/hypothesis/receipt audit + numerical verification of `c(d, q)` on 7 pairs up to $x \le 10^7$, `승격`, 2026-12-09).

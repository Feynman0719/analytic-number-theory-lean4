# Category A Conditional Interface Audit (`*Input` Specification Check)

> This document identifies the assumptions accepted by the conditional arithmetic theorems and compares them with their literature sources. Lean checks the implications from these assumptions. The four Fourier extremal bounds are unconditional. Published results and finite data still need to be connected to their exact Lean interfaces.

---

## Summary Table

| Package | Interface (`Prop`) | File | Literature Source | Input Scope |
|---|---|---|---|---|
| `rh-prime-gap-tail` | `PrimeTail.RHPrimeGapInput` | [`TailSource.lean`](./lean/rh-prime-gap-tail/src/TailSource.lean), [`TailArithmetic.lean`](./lean/rh-prime-gap-tail/src/TailArithmetic.lean) | Erdős et al., *Math. Ann.* 388 (2024), Thm 1.9, 2.3 & §5; Oliveira e Silva et al. (2014) | **Explicit input** (3 fields: gap table $\le 1476$, maximal gap under RH, truncated explicit formula + Schur row/diagonal bounds) |
| `cmqr-extremal-series` | `CMQR.GRHExplicitInput`, `APExplicitInput`, `Order4ExplicitInput`, `Order5ExplicitInput` | [`Arithmetic.lean`](./lean/cmqr-extremal-series/half/Arithmetic.lean), [`Progressions.lean`](./lean/cmqr-extremal-series/half/Progressions.lean), [`SeriesArithmetic.lean`](./lean/cmqr-extremal-series/series/SeriesArithmetic.lean) | Carneiro–Milinovich–Quesada-Herrera–Ramos (2024, `arXiv:2404.08380`), Thm 3 & Thm 6 | **Explicit input** (high-level black-box bridge `limsup ≤ D(k)` matching CMQR Thm 3 & 6) |
| `pair-correlation-c1` | `PairCorrelation.MontgomeryInput` | [`PCMontgomery.lean`](./lean/pair-correlation-c1/src/PCMontgomery.lean) | Montgomery (1973), Pair Correlation Theorem under RH | **Explicit input** (4 unconditional properties of `riemannZeta` zeros + 1 unit-band asymptotic on $[-1,1]$) |
| `fourier-extremal-cplus4` | `SplineGap.MalkoInput`, `FiniteData` | [`Malko.lean`](./lean/fourier-extremal-cplus4/upper/Malko.lean), [`PrimeResult.lean`](./lean/fourier-extremal-cplus4/upper/PrimeResult.lean) | Malko (2026) / Carneiro–Milinovich–Soundararajan (2019, *Comment. Math. Helv.*) | **Explicit input** (explicit formula + 3 analytic sum bounds for $x \ge 2\times 10^{18}$ + gap bound after prime starts up to $2\times 10^{18}$) |

---

## Detailed Field-by-Field Check

### 1. `PrimeTail.RHPrimeGapInput` (`rh-prime-gap-tail`)
- `table : Table1476`: `∀ x ∈ [10^4, 10^18], ∀ n, x ≤ p_n ≤ 2x → gap n ≤ 1476`. Matches Oliveira e Silva–Herzog–Pardi (2014), where the maximal prime gap below $2 \times 10^{18}$ is $1476$ (at $p = 1{,}425{,}172{,}824{,}437{,}699{,}411$).
- `maximal`: Under `RiemannHypothesis`, for $x > 10^{18}$ and $x \le p_n \le 2x$, `gap n < (4/3)√x log x ∧ gap n < 0.001 x`. Matches Erdős et al. Thm 2.3 & §5.
- `truncation`: Under `RiemannHypothesis`, for $x > 10^{18}$ and $2 \le \delta x$, $0 < \delta < \log x/(3\sqrt{x})$, yields finite `(c, gamma)` satisfying:
  - `explicit_error`: `|ψ((1+δ)y) - ψ(y) - δy| ≤ √y ‖∑ c_j e^{-iγ_j log y}‖ + 10 log(3x) log log(3x)` on `x ≤ y, (1+δ)y < 3x` (Erdős et al. Thm 1.9, cutoff $3x$).
  - `row_bound`: `∑_j 1/(6 + (γ_i - γ_j)^2) ≤ (1/2 + log(|γ_i|/(2π)))/(2√6)` (Erdős et al. §5 eq. (17)).
  - `diagonal_bound`: `∑_i ‖c_i‖^2 rowWeight(γ_i) ≤ (9.942/(153/4)) δ (log(2/δ))^2` (Erdős et al. §5 eq. (18)).
- **No sign inversions or vacuous domain conditions found.**

### 2. `CMQR.*ExplicitInput` (`cmqr-extremal-series`)
- `GRHExplicitInput`: `cubicLimsup ≤ (D (1/2) : EReal)` over primitive order-3 Dirichlet characters ($q \to \infty$).
- `APExplicitInput`: `progressionLimsup ≤ (D 3 : EReal)` over reduced residue classes $\gcd(a,q)=1$ ($q \to \infty$).
- `Order4ExplicitInput` / `Order5ExplicitInput`: `orderLimsup 4 ≤ (D (1/3) : EReal)` and `orderLimsup 5 ≤ (D (1/4) : EReal)` over Dirichlet characters of exact order $4$ and $5$ ($q \to \infty$).
- **Scope note**: These interfaces directly encode the conclusions of CMQR (2024) Theorems 3 and 6 as `EReal` inequalities; the Weil explicit formula proof of those theorems is external to this Lean package.

### 3. `PairCorrelation.MontgomeryInput` (`pair-correlation-c1`)
- `finite_window`: `(stripZeros T).Finite` (unconditionally true for `riemannZeta`).
- `positive_count`: `∀ᶠ T in atTop, 0 < N T` (unconditionally true by Riemann–von Mangoldt).
- `positive_factor`: `∀ᶠ T in atTop, ∀ u, 0 ≤ formFactor T u` (unconditionally true since both `4/(4 + (γ-γ')^2)` and `cos(2π(γ-γ') u log T / (2π))` are positive-definite kernels).
- `pairing`: `pair T h / N T = ∫ u, hat h u * formFactor T u` for even Schwartz `h` (unconditionally true by Fourier inversion).
- `unit_band`: `Tendsto (∫ u in Icc (-1) 1, g u * formFactor T u) atTop (𝓝 (g 0 + ∫ u in (-1)..1, |u| * g u))` for continuous `g` (Montgomery's Pair Correlation Theorem under RH).
- **No sign inversions or vacuous domain conditions found.**

### 4. `SplineGap.MalkoInput` & `FiniteData` (`fourier-extremal-cplus4`)
- `MalkoAt x` encodes the Weil explicit formula for the compactly supported $B_{14}$ witness $W$ at scale $x \ge 2 \times 10^{18}$ under RH, with four summability fields, the identity `explicit_formula`, the zero-sum bound (`zero_estimate`), exterior prime-sum bound when `¬ Gap x` (`exterior_estimate`), and prime-power bound (`power_estimate`).
- [`FiniteData`](./lean/fourier-extremal-cplus4/upper/PrimeTransfer.lean#L9) requires that every prime $q$ with $11 \le q \le 2 \times 10^{18}$ admits a prime $p>q$ with $p-q \le (\log q)^2$. The Lean lemmas `small` and `finiteRange` derive prime existence for real starts $4 \le x \le 2 \times 10^{18}$.
- Malko's preprint uses an eightfold spline. The pending literature step is to derive the fields of `MalkoAt` for the fourteenfold witness `W` and the scales in this repository. The finite gap bound is also supplied as a hypothesis. [Malko preprint](https://zenodo.org/records/24545692)

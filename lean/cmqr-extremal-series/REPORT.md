# Two-Sided Unconditional CMQR Fourier Extremal Records for GRH Least Non-Residues and Least Primes in Arithmetic Progressions

## Overview

This directory contains **84 Lean 4.36.0 modules** (46 base modules in `half/` + 38 incremental series modules in `series/`, building on `lean/fourier-extremal-cplus4/upper/`'s `Reflect`/`ZPoly` helpers) independently compiled with `-DautoImplicit=false -DwarningAsError=true` (0 errors, 0 warnings, 0 forbidden tokens) and cross-checked by `lean4export` + `nanoda_bin v0.4.32` with strict axiom enforcement (`[propext, Classical.choice, Quot.sound]` only, 0 typechecker errors across all exports).

### 1. Layer 1 — Unconditional Two-Sided Theorems (Full CMQR $L^1$ Space)

For $k > 0$, let $\mathcal{C}(k)$ (`CMQR.C k` in `half/Extremum.lean`) be the supremum of

$$
\frac{2\pi}{\lVert F\rVert_1} \left[\int_{-\infty}^0 G(t)e^{\pi t}\,dt - \int_0^\infty \bigl(G_-(t) + k G_+(t)\bigr)e^{\pi t}\,dt\right]
$$

over all nonzero $F \in L^1(\mathbb{R};\mathbb{C})$ with real-valued Fourier transform $G(t) = \widehat{F}(t)$ and integrable gain (no support, evenness, or smoothness restrictions), and let $D(k) = \mathcal{C}(k)^{-2}$.

Every theorem below holds **unconditionally** (zero external hypotheses) and strictly improves both endpoints derived from [CMQR, Theorem 5](https://arxiv.org/html/2404.08380v2). The literature endpoints in the table are rounded approximations.

| Parameter $k$ | Arithmetic Target (GRH) | CMQR (2024), Approximate Endpoints | Certified Two-Sided Theorem | Width | Lean Declaration |
|---:|---|---:|---|---:|---|
| $k = 1/2$ | Cubic non-residue ($n_\chi$, order 3) | $(0.660123,\; 0.670631)$ | $0.6624 < D(1/2) < 0.664360599$ | $0.001961$ | `CMQR.D_half_two_sided` |
| $k = 3$ | Least prime in AP, `p(a,q)` | $(0.885980,\; 0.888621)$ | $0.886431 < D(3) < 0.886591$ | $0.000160$ | `CMQR.D_three_two_sided` |
| $k = 1/3$ | Quartic non-residue ($n_\chi$, order 4) | $(0.602971,\; 0.613011)$ | $0.605844 < D(1/3) < 0.609480801$ | $0.003637$ | `CMQR.D_third_two_sided` |
| $k = 1/4$ | Quintic non-residue ($n_\chi$, order 5) | $(0.561021,\; 0.576486)$ | $0.568770 < D(1/4) < 0.572409190$ | $0.003639$ | `CMQR.D_quarter_two_sided` |

- **Primal Upper Bounds**: Rational Cayley-transform witnesses $F(x) = \frac{a}{\pi}e^{2icx}z^2 H(2z-1)^2$ ($z=(1+2iax)^{-1}$) with exact circle Parseval norm $\lVert F\rVert_1 = \frac12\sum h_j^2$ (`Cayley.lean`), explicit Laplace/Fourier spectrum (`Spectrum.lean`), degree-28 even Taylor upper bound for $e^{-sx}$, and integer Bernstein subdivision (`HalfInteger.lean`, `PrimalBernstein.lean`, `APInteger.lean`, `ThirdInteger.lean`, `QuarterInteger.lean`).
- **Global Dual Lower Bounds**: Weak duality (`CMQR.weakDual`) on the full $L^1$ space paired with rational piecewise-exponential step witnesses whose Fourier transforms are enclosed globally via rational polynomial charts (`PackedChart.lean`, `PackedCover.lean`) and independently cross-checked via a 134,001-node mesh + analytic tail theorem (`MeshCertificate.lean`).

### 2. Layer 2 — Interface-Conditional GRH Arithmetic Consequences

Under explicit literature interfaces encoding CMQR Theorems 3 & 6 (`GRHExplicitInput`, `APExplicitInput`, `Order4ExplicitInput`, `Order5ExplicitInput`; none declared as axioms):
- `CMQR.cubicNonresidue`: $\limsup_{q\to\infty} n_\chi/(\log q)^2 < 0.664360599$ (primitive order-3 Dirichlet characters).
- `CMQR.leastPrimeSeries`: $\limsup_{q\to\infty} p(a,q)/(\varphi(q)\log q)^2 < 0.886591$ (reduced residue classes $\gcd(a,q)=1$).
- `CMQR.quarticNonresidue` / `CMQR.quinticNonresidue`: $\limsup_{q\to\infty} n_\chi/(\log q)^2 < 0.609480801$ (order 4) and $< 0.572409190$ (order 5).

### 3. Independent Kernel Verification Summary

- `half/` (`final.ndjson`): **52,551 declarations, 0 `nanoda_bin` errors** (124 public theorems).
- `half/` auxiliary methods (`methods.ndjson`): **52,271 declarations, 0 `nanoda_bin` errors** (19 public theorems).
- `series/` (`series.ndjson`): **52,866 declarations, 0 `nanoda_bin` errors** (146 public theorems).

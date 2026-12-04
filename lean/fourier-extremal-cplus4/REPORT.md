# Two-Sided Unconditional Fourier Extremal Bounds for $1/\mathcal{C}^+(4)$ and RH-Conditional Short-Interval Primes

## Overview

This directory contains **289 Lean 4.36.0 modules** (83 upper-bound modules in `upper/` + 206 global dual lower-bound modules in `dual/`) independently cross-checked by `lean4export` + `nanoda_bin v0.4.32` with strict axiom enforcement (`[propext, Classical.choice, Quot.sound]` only, 0 errors, 0 warnings, 0 forbidden keywords).

### 1. Unconditional Two-Sided Theorem (`SplineGap.Dual.unconditionalTwoSided`)

Let $\mathcal{C}^+(4)$ (`SplineGap.Cplus4` in `upper/Extremal.lean`) be the supremum of

$$
\frac{g(0) - 4\int_{|t|>1} \max(\hat{g}(t), 0)\,dt}{\int_{-\infty}^{\infty} |g(x)|\,dx}
$$

over all continuous, even, integrable real functions $g$ with positive $L^1$ mass and integrable positive Fourier tail on $\lbrace |t|>1\rbrace$. With **zero external hypotheses and zero free parameters**:

$$
0.85104 \;<\; \frac{1}{\mathcal{C}^+(4)} \;<\; 0.8510511196544499.
$$

- **Upper Bound (`upper/FourierResult.lean`: `SplineGap.unconditional`)**:
  - Proves $1/\mathcal{C}^+(4) < 8510511196544499 / 10^{16}$ using an optimized 14-fold B-spline ($B_{14}$) witness with 157 exact rational coefficients (denominator $10^{15}$, scale $28t$, support radius $163/28$).
  - Improves F. Malko's 2026-11-26 bound (`0.851051124384193`, Zenodo `24545692`) by **$4.7297431 \times 10^{-9}$**.
  - Independently verified by `nanoda_bin v0.4.32`: **59,518 declarations, 0 errors** (557 public theorems checked).
- **Global Dual Lower Bound & Combined Two-Sided Theorem (`dual/DualNumerical.lean`: `SplineGap.Dual.unconditionalTwoSided`)**:
  - Proves $(5319 : \mathbb{R})/6250 < 1/\mathcal{C}^+(4)$ for the exact same `SplineGap.Cplus4` via a periodic piecewise-linear $\times \mathrm{sinc}(x/L)$ dual witness ($L=200, n=32768$; 262,144 phase recurrences, 32,768 node checks, 3 integer convolutions kernel-verified) and Gaussian approximate identity (requiring no extra $\hat{g} \in L^1$ assumption on `Admissible`).
  - Pins down the global optimum $1/\mathcal{C}^+(4)$ to within $1.112 \times 10^{-5}$ ($< 0.00131\%$) inside the kernel.
  - Independently verified by `nanoda_bin v0.4.32`: **88,548 declarations, 0 errors** (241 public theorems checked).

### 2. RH-Conditional Short-Interval Prime Consequence (`upper/PrimeResult.lean`: `SplineGap.primeInterval`)

- `SplineGap.witnessMargin` proves **unconditionally** that the contradiction margin exceeds $1.0808$ for all $x \ge 2 \times 10^{18}$ using kernel-proved derivative norms of the $B_{14}$ witness.
- `SplineGap.primeInterval` proves that for all real $x \ge 4$, there exists a prime $p$ with

$$
x < p \le x + 0.8510511196544499\sqrt{x}\log x,
$$

  taking three **explicit hypotheses** (`RiemannHypothesis`, `MalkoInput` encoding Malko's explicit formula and analytic sum bounds for $x \ge 2 \times 10^{18}$, and `FiniteData` requiring a prime gap of at most $(\log q)^2$ after each prime $q$ from 11 through $2 \times 10^{18}$). The fourteenfold witness estimates and the finite gap data enter as hypotheses. See the [interface audit](../../INTERFACE_AUDIT.md#4-splinegapmalkoinput--finitedata).

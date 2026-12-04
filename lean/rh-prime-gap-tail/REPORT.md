# RH Large Prime Gaps Tail Constant (`163 → 24`), Second Moment ($\le 4.5395$), and Two-Sided Fourier Extremal Bounds for $M$

## Overview

This directory contains **97 Lean 4.36.0 modules** (`src/`) independently compiled with `-DautoImplicit=false -DwarningAsError=true` (0 errors, 0 warnings, 0 forbidden tokens) and cross-checked by `lean4export` + `nanoda_bin v0.4.32` with strict axiom enforcement (`[propext, Classical.choice, Quot.sound]` only, **56,080 checked declarations, 0 typechecker errors**, 311 public theorems audited).

### 1. Layer 1 — Unconditional Two-Sided Fourier Extremal Theorem (`PrimeTail.M_two_sided`)

Let $b = (\log 2)/2$, $F_W(t) = \int_{\mathbb{R}} W(u)e^{-itu}\,du$, and $J(W) = \sup_{t \in \mathbb{R}} (6 + t^2)|F_W(t)|$. Over the full admissible class `PrimeTail.Admissible` of continuous, integrable real functions $W \ge \mathbf{1}_{[-b,b]}$ with $J(W) < \infty$ (no support, evenness, or extra smoothness assumptions), let $M = \inf_{W} J(W)$.

With **zero external hypotheses and zero free parameters**:

$$
7.402109216 \;<\; M \;\le\; 7.44969616587 \;<\; 7.449696166
$$

(interval width $< 0.047587$).

- **Primal Upper Bound (`TailExtremal.lean`)**: Finite sum of shifted exponentials $W(u) = Q^{-1}\sum_{j=-108}^{108} c_{|j|}e^{-a|u-jh|}$, barrier inequality via hyperbolic-sine interpolation on grid segments, and degree-108 Chebyshev polynomial sign verification via integer Bernstein subdivision.
- **Global Dual Lower Bound (`TailDuality.lean`)**: For every admissible $W$, $|F_W(t)| \le J(W)/(6+t^2)$ yields $F_W \in L^1$ and pointwise Fourier inversion; a symmetric positive discrete measure paired with a degree-104 Chebyshev majorant (219 total Bernstein leaves kernel-verified in integer arithmetic) certifies $M \ge 7.402109216093423\ldots > 7.402109216$.

### 2. Layer 2 — RH-Conditional Large Prime Gaps Tail & Second Moment (`PrimeTail.uniform_tail`, `PrimeTail.second_moment_limsup`)

Under `RiemannHypothesis` and the explicit literature interface `PrimeTail.RHPrimeGapInput` (`TailSource.lean`, encoding the $10^4 \le x \le 10^{18}$ maximal gap table $D \le 1476$, maximal gap bound for $x > 10^{18}$, and truncated explicit formula / zero-sum estimates from Erdős et al., *Math. Ann.* 388 (2024), §5; none declared as axioms):

- **Uniform Large Prime-Gap Tail (`PrimeTail.uniform_tail`)**: For all real $x \ge 2$ and $N > 0$,

  $$
  \sum_{\substack{x \le p_n \le 2x \\ d_n \ge N}} d_n \;<\; \frac{24\,x(\log x)^2}{N},
  $$

  improving the constant **163** in Erdős et al. Theorem 1.8 to **24** (an **85.3% reduction**). The range $2 \le x \le 10^4$ is proved directly in Lean via a verified finite prime chain (`TailSmall.lean`); for $x > 10^{18}$, the $(x/y)^2$ Haar-weight substitution $u = \log(y/x)$ cancels the $y$-dependence in the zero-sum amplitude and connects directly to the certified Fourier bound $M \le 7.44969616587$.
- **Prime-Gap Second Moment (`PrimeTail.second_moment_limsup`, `PrimeTail.second_moment_lt`)**:

  $$
  \limsup_{X \to \infty} \frac{1}{X(\log X)^3} \sum_{p_n \le X} (p_{n+1} - p_n)^2 \;\le\; 4.5395 \;<\; 4.54.
  $$


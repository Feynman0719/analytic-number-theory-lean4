# Ingham Zero-Density Theorem in Lean 4

## Overview

This directory contains an unconditional Lean 4.36.0 formalization of **Ingham's (1940) zero-density theorem** across 6 stages (69 modules, 8,617 Lean lines), with zero unformalized literature hypotheses (uses selected explicit-formula / analytic helpers adapted from PNT+).

## Main Theorems

- **Ingham Zero-Density** (`stage6/control-stage6.9mTAxi/TargetDraft.lean`: `control_ingham_density`):
  There exists $C > 0$ such that for all real $\frac{1}{2} \le \sigma \le 1$, $T \ge 2$, and every finite set $S$ of zeros $\rho$ of $\zeta$ with $\sigma \le \Re \rho$ and $0 < \Im \rho \le T$,

```math
\sum_{\rho \in S} \mathrm{mult}(\rho) \;\le\; C\,T^{\frac{3(1-\sigma)}{2-\sigma}} (\log T)^5.
```

- **Shifted Fourth Moment of $\zeta(1/2 + it)$** (`stages1-5/runs/control-fourth.3Gkple/FourthMoment.lean`: `Fourth.shifted_fourth_moment`), uniformly for $T\ge2$ and $0\le e\le1$.

```math
\int_e^{T+e} \lvert \zeta(1/2 + it) \rvert^4 \,dt \;\ll\; T (\log T)^4.
```

## Verification & Reproduction

- **Compiler**: Lean 4.36.0, `-DwarningAsError=true`, 0 `sorry`, 0 custom axioms, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`.
- **Independent Kernel Check**: `lean4export` + `nanoda_bin v0.4.32` (**66,949 declarations, 0 errors**).
- **Reproduce**: From the repository root, run `python3 scripts/verify_all.py ingham` (CI logs are uploaded as GitHub Actions artifacts).

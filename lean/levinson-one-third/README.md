# Levinson's $\kappa > 1/3$ Theorem (Young 2010) in Lean 4

## Overview

This directory contains an unconditional Lean 4.36.0 formalization of **Levinson's (1974) theorem** via **M. P. Young's (2010) short proof** across 4 stages (28 modules, 11,001 Lean lines), with zero unformalized literature hypotheses.

## Main Theorem (`final/LevinsonFinal.lean`: `Levinson.proportion_gt_one_third`)

Counting zeros of $\zeta(s)$ in the critical strip $0 < \operatorname{Re} s < 1$, $0 < \operatorname{Im} s < T$ with analytic multiplicity (`N(T)`) and those on $\operatorname{Re} s = 1/2$ (`N₀(T)`):

$$
\frac{1}{3} \;<\; \liminf_{T \to \infty} \frac{N_0(T)}{N(T)}.
$$

## Stage Layout

- `stage1/`: Analytic zero counts, Riemann–von Mangoldt asymptotic, and Levinson–Littlewood reduction.
- `stage2a/`: Gamma-ratio derivatives, smooth approximate functional equation, and diagonal Euler factorization.
- `stage2b/`: Reciprocal zeta polylog bound and Young's shifted-moment asymptotic (Lemmas 3 & 7).
- `final/`: Cauchy-circle differentiation, weight removal, rational parameter certificate ($P(u)=u, Q(v)=1-v, R=13/10, \theta=499/1000$), and final assembly (`LevinsonFinal.lean`).

## Verification & Reproduction

- **Compiler**: Lean 4.36.0, `-DautoImplicit=false -DwarningAsError=true`, 0 `sorry`, 0 custom axioms, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`.
- **Independent Kernel Check**: `lean4export` + `nanoda_bin v0.4.32` (**70,093 declarations, 0 errors**).
- **Reproduce**: From the repository root, run `python3 scripts/verify_all.py levinson` (upstream dependencies `ingham` and `short-interval-primes` are resolved automatically; CI logs are uploaded as GitHub Actions artifacts).

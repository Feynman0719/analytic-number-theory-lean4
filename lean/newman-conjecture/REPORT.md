# Newman's Conjecture ($\Lambda \ge 0$) in Lean 4

## Overview

This directory contains an unconditional Lean 4.36.0 formalization of **Newman's conjecture** ($\Lambda \ge 0$, first proved by B. Rodgers and T. Tao, *Forum Math. Pi* 8, 2020, and simplified by A. Dobner, [*Acta Arith.* 201, 2021](https://arxiv.org/abs/2005.05142)), using an ODE-free proof via vertical Gaussian averages, Bohr phase recurrence, Borel–Carathéodory / Liouville, and Hurwitz transfer (34 modules, 2,759 Lean lines).

## Headline Theorems (`NewmanMain.lean`)

- `Newman.infinitely_many_nonreal_zeros`: For every $\varepsilon > 0$ and $R > 0$, there exists $z \in \mathbb{C}$ with $\lVert z \rVert > R$, $\Im  z \neq 0$, and $H(-\varepsilon, z) = 0$.
- `Newman.nonreal_zero_set_infinite`: For every $\varepsilon > 0$, the set $\lbrace z \in \mathbb{C} : \Im  z \neq 0 \land H(-\varepsilon, z) = 0\rbrace$ is infinite.
- `Newman.realZeroTimes_nonnegative`: For every $t \in \mathbb{R}$, if all zeros of $H(t, \cdot)$ are real, then $t \ge 0$.
- `Newman.threshold_nonnegative` / `Newman.newman_conjecture`: If $\Lambda < t \implies t \in \mathrm{realZeroTimes}$, then $\Lambda \ge 0$; hence $0 \le \inf(\mathrm{realZeroTimes})$. *(The non-vacuous content lives in `realZeroTimes_nonnegative` and `infinitely_many_nonreal_zeros`.)*

Here $H(t, z)$ is defined directly from Mathlib's `completedRiemannZeta₀` / `riemannZeta` via

$$
\Phi(u) = \sum_{n=0}^{\infty} \bigl(2\pi^2 n^4 e^{9u} - 3\pi n^2 e^{5u}\bigr) e^{-\pi n^2 e^{4u}}, \qquad
H(t, z) = \int_0^\infty e^{t u^2} \Phi(u) \cos(z u)\,du,
$$

connected by `Newman.heat_xi`: $8 H(-\varepsilon, -2i(s - 1/2)) = X_\varepsilon(s)$.

## Verification & Reproduction

- **Compiler**: Lean 4.36.0, `-DautoImplicit=false -DwarningAsError=true`, 0 `sorry`, 0 custom axioms, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]` (90 public declarations audited).
- **Independent Kernel Check**: `lean4export` + `nanoda_bin v0.4.32` (**60,225 declarations, 0 errors**).
- **Reproduce**: From the repository root, fetch the Mathlib cache and run `python3 scripts/verify_all.py newman`. For an independent check of all 90 roots, install the [pinned kernel](../../README.md#independent-kernel-replay) and run `sh scripts/verify_newman.sh`.

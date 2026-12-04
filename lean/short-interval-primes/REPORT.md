# Short-Interval Prime Number Theorem ($\theta > 5/8$) in Lean 4

## Overview

This directory contains an unconditional Lean 4.36.0 formalization of **Ingham's (1937) short-interval prime number theorem** (`TargetDraft.lean`: `control_ingham_short_primes`):

- For every $\theta > 5/8$,

$$
\psi(x + x^\theta) - \psi(x) \sim x^\theta \qquad (x \to \infty).
$$

- For every $\varepsilon > 0$, there exists $C > 0$ such that $p_{n+1} - p_n \le C p_n^{5/8 + \varepsilon}$ for all sufficiently large $n$.

## Upstream Attribution

This project builds substantially on upstream open-source Lean 4 code:
- **SALT** (`jyh/salt`): 462 of the 481 public declarations come from modules adapting SALT's Vinogradov–Korobov-type power zero-free region ($`1 - \Re \rho \ge c / ((\log \lvert\gamma\rvert)^{3/4}(\log\log \lvert\gamma\rvert)^3)`$).
- **PNT+** (`PrimeNumberTheoremAnd`) and this repository's `ingham-zero-density` formalization: provide the explicit-formula and zero-density foundations.

Original assembly modules in this directory combine Weyl subconvexity ($\lvert\zeta(1/2+it)\rvert \ll t^{1/6}\log t$), Weyl zero-density ($N(\sigma, T) \ll_\eta T^{(8/3+\eta)(1-\sigma)}\log^3 T$), and the zero-free region into `control_ingham_short_primes`.

## Verification & Reproduction

- **Compiler**: Lean 4.36.0, `-DwarningAsError=true`, 0 `sorry`, 0 custom axioms, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`.
- **Independent Kernel Check**: `lean4export` + `nanoda_bin v0.4.32` (**80,749 declarations, 0 errors**).
- **Reproduce**: From the repository root, run `python3 scripts/verify_all.py short-interval-primes` (upstream dependency `ingham` is resolved automatically; CI logs are uploaded as GitHub Actions artifacts).

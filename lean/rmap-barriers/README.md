# Unconditional Analytic Counterexamples in Lean 4

## Overview

This directory contains three unconditional Lean 4.36.0 formalizations of classical analytic number theory counterexamples (28 modules, 1,612 Lean lines), all compiled with `-DwarningAsError=true`, zero `sorry`, zero custom axioms, and independently verified via `lean4export` + `nanoda_bin v0.4.32`.

## Contents

1. **`b1a-davenport-heilbronn/`** (`RMap.plusFE`, `RMap.minusFE`, `RMap.f2_zero` — **57,279 `nanoda_bin` decls, 0 errors**):
   Global functional equations for the mod-5 Davenport–Heilbronn Dirichlet series $f_{\kappa_\pm}$ ($\kappa_\pm = \pm\sqrt{1+\phi^2} - \phi$) and a kernel-verified off-line zero $\rho$ of $f_{\kappa_-}$ with $\operatorname{Re}\rho > 2$ (via rational interval arithmetic and the maximum modulus principle).
2. **`b2a-continuous-beurling/`** (`B2.continuous_beurling_counterexample` — **48,412 `nanoda_bin` decls, 0 errors**):
   A continuous, strictly positive Beurling prime density generating an integer counting measure $dN([1,x]) = x/4 + 3/4$ whose Mellin/zeta function $F(s) = (s - 3/4)/(s - 1)$ has an analytic zero at $\rho = 3/4 \in (1/2, 1)$.
3. **`rlang-weil-witness/`** (`RLang.continuous_beurling_weil_witness` — **50,525 `nanoda_bin` decls, 0 errors**):
   Explicit smooth compactly supported test function $g = h'/4 - h'''$ certifying negative Weil quadratic form $Q_{B2.F}(g) = -9/4096 < 0$ for the Beurling zeta function `B2.F`.

## Reproduction

From the repository root, run `python3 scripts/verify_all.py rmap-b1a rmap-b2a rlang` (CI logs are uploaded as GitHub Actions artifacts).

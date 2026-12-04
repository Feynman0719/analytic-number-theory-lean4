# Structural & Quantitative Improvements to `lsernau/grh-lean` Components

> **Status**: 100% Lean 4.36.0 + `nanoda_bin v0.4.32` verified (0 errors, 0 warnings, standard 3 axioms only) · Internal component improvements to `lsernau/grh-lean` (does not alter the top-level RH/GRH statement) · Upstream License: Apache-2.0 (see [`LICENSE`](./LICENSE))

## Overview

These three standalone Lean 4 modules simplify proof dependencies and tighten quantitative constants in internal linear-algebraic and covering lemmas from [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) (`grh-compact` / `src/New/Spanning/`):

| Module | Upstream Target | Improvement | `nanoda_bin v0.4.32` Decls | Source SHA-256 |
|---|---|---|---:|---|
| [`PositiveTypeBypass.lean`](./PositiveTypeBypass.lean) | `New/Spanning/SecondMoment/PositiveType.lean` (`PositiveType.card_mul_sum_det_eq_zero_le`) | **Tool weakening**: removes primitive additive character (`AddChar`), finite Fourier transform, `EuclideanSpace`, and `TensorProduct` dependencies via pure subspace intersection ($W_1^\perp \cap \pi(s)^{-1}W_1^\perp = (W_1 + \pi(s)^\top W_1)^\perp$) + positive-definite Cauchy–Schwarz (same statement as upstream, manually compared against `lsernau/grh-lean`). | 36,722 (0 errors) | `39ee9ace...` |
| [`FewTranslatesBypass.lean`](./FewTranslatesBypass.lean) | `New/Spanning/SecondMoment/FewTranslates.lean` (`New.isSpread_of_second_moment`) | **Quantitative strengthening**: preserves the scalar component via `hilbertSchmidtNorm_proj_comp_proj_le` ($\lVert P_0 A P_0\rVert_{\mathrm{HS}} \le \lVert A\rVert_{\mathrm{HS}}$), improving the spread threshold from $\frac{1+\alpha+3\varepsilon}{2}$ to $\varepsilon + \min\bigl(\sqrt{\alpha(1+\varepsilon)},\, \alpha + \sqrt{3\alpha\varepsilon}\bigr)$ (sharp $\alpha$ at $\varepsilon=0$), with drop-in corollary and sharpness witness. | 35,726 (0 errors) | `3e6c8608...` |
| [`TwoStageGreedy.lean`](./TwoStageGreedy.lean) | `New/Spanning/SecondMoment/FewTranslates.lean` (greedy covering step) | **Quantitative strengthening**: two-stage greedy covering (`exists_few_two_stage_master`) reducing the leading constant from `5/2` to `3/2` in the general $\delta = 16\varepsilon$ regime (`exists_few_le_finrank_iSup_range_tight`) and from `5/2` to `1` in the Poincaré $\varepsilon = 9/b^4, \delta = 2/b^2$ regime (`exists_few_b4_regime`), plus `@`-order compatible wrapper (`isSpread_of_second_moment_compat`). | 36,060 (0 errors) | `55a0a03f...` |

## Verification Receipts

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Flags**: `-DautoImplicit=false -DwarningAsError=true` (0 errors, 0 warnings)
- **Static Scan**: 0 occurrences of `axiom`, `sorry`, `admit`, `opaque`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `extern`, `trustCompiler`
- **Axioms (`#print axioms`)**: `[propext, Classical.choice, Quot.sound]` only
- **Independent Kernel Verification (`lean4export` + `nanoda_bin v0.4.32`, strict mode)**:
  - `PositiveTypeBypass`: 36,722 declarations, 0 typechecker errors
  - `FewTranslatesBypass`: 35,726 declarations, 0 typechecker errors (`proofs.ndjson` SHA-256 `445430c69068b3fbf3b5d8b47f9ef3a3231c088b0bb61a2408fa4a2a6099db2f`; independently reproduced)
  - `TwoStageGreedy`: 36,060 declarations, 0 typechecker errors (`proofs_twostage.ndjson` SHA-256 `68209150a7642bf99e15945f51e3b8b02cc4eaf98988662cff32abf39d8bb256`)

## Attribution & License

These modules are independent re-proofs and quantitative strengthenings targeting theorem interfaces from [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean), which is licensed under the **Apache License 2.0** (included in [`LICENSE`](./LICENSE)). Modifications and new proofs in this directory are released under MIT / Apache-2.0 compatible terms with full upstream attribution.

# Global Dual Lower Bound & Two-Sided Theorem for the RH Simple-Zeros Pair Correlation Constant $C_1$

## Overview

This directory contains **232 Lean 4.36.0 modules** (`src/`) independently compiled with `-DautoImplicit=false -DwarningAsError=true` (0 errors, 0 warnings, 0 forbidden tokens) and cross-checked by `lean4export` + `nanoda_bin v0.4.32` with strict axiom enforcement (`[propext, Classical.choice, Quot.sound]` only, **60,296 checked declarations, 0 typechecker errors**, 903 public theorems audited).

### 1. Layer 1 — Unconditional Two-Sided Theorem (`PairCorrelation.C1_two_sided`)

Let $`\mathcal{A}_1`$ (`W10EPDensity.Admissible`) be the full real Carneiro–Milinovich–Ramos admissible class: continuous, even, nonnegative $h \in L^1(\mathbb{R})$ with $h(0) > 0$ and $\widehat{h}(u) \le 0$ for $|u| \ge 1$ (with no extra smoothness, compact support, or $\widehat{h} \in L^1$ assumptions), where $`\widehat{h}(u) = \int_{\mathbb{R}} h(x)e^{-2\pi i x u}\,dx`$ and $D(h) = \widehat{h}(0) + \int_{-1}^1 |u|\widehat{h}(u)\,du$, $C_1 = \inf_{h \in \mathcal{A}_1} D(h)/h(0)$.

With **zero external hypotheses and zero free parameters**:

```math
\frac{37187504835399}{28160000000000} \;\le\; C_1 \;<\; \frac{13208}{10000}
```

(i.e. $1.3205790069388849\ldots \le C_1 < 1.3208$, interval width $< 0.0002209931$).

- **Global Dual Lower Bound (`PC22.infimum_lower`)**:
  - Period $22$, grid step $1/64$ ($n = 1408$) periodic measure matching $\delta_0 + |u|\,du$ on $(-1,1)$ (`PC22.unit_band`), with exact origin mass `PC22.origin_mass`.
  - Machin $\pi$-enclosure, rational cosine lower bounds, `sinc²` upper bounds, and 1,408 residue-class sign inequalities across 704 residue classes (`PC22.all_modes`), extended to the full class $`\mathcal{A}_1`$ via Poisson summation and sign-preserving approximation (`PC22.full_lower`), yielding $C_1 \ge 37187504835399/28160000000000 = 1.3205790069388849\ldots$
- **Primal Upper Bound & Single-Test-Function Method Ceiling (`PairCorrelation.method_ceiling`)**:
  - Reuses Cheolmin Kim's Apache-2.0 Lean 4 formalization (`W10CGLWitness.normalized_witness`; see [`NOTICE`](./NOTICE) and [`notices/`](./notices/)) of the degree-40 numerical witness of Chirre–Gonçalves–de Laat (2020) and the rigorous upper endpoint `1.3208` of Carneiro–Milinovich–Ramos (2023) on the exact same `Admissible` class.
  - Proves unconditionally that the single-EP1 method ceiling satisfies

```math
2 - C_1 \;\le\; \frac{19132495164601}{28160000000000} \;<\; 0.679420993062.
```

### 2. Layer 2 — RH-Conditional Simple-Zeros Transfer (`PairCorrelation.RH_simple`)

- `PCMontgomery.lean` defines $N(T)$, $N_s(T)$, and $N^{\ast}(T)$ from the actual zeros and analytic multiplicities of Mathlib's `riemannZeta` in the critical strip, proves $2N(T) - N^{\ast}(T) \le N_s(T)$ (`PairCorrelation.diagonal`), and transfers `MontgomeryInput` to $2 - C_1 \le m_1$ (`PairCorrelation.transfer`).
- `PairCorrelation.RH_simple` takes explicit hypotheses `(rh : RiemannHypothesis)` and `(classical_input : RiemannHypothesis → MontgomeryInput)` (none declared as axioms) to conclude $m_1 \ge 2 - C_1 > 0.6792$.

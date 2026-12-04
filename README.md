# Analytic Number Theory in Lean 4 + `nanoda_bin`

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![nanoda_bin](https://img.shields.io/badge/Kernel%20Cross--Check-nanoda__bin%20v0.4.32-brightgreen.svg)](https://github.com/ammkrn/nanoda_lib)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-success.svg)](#verification--reproducibility)
[![License: MIT / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2B%20Apache--2.0-yellow.svg)](#license)

[한국어 README (README.ko.md)](./README.ko.md) · [Interface Audit (`*Input`)](./INTERFACE_AUDIT.md) · [Pritsker Problem 1.4 Report](./lean/pritsker-problem-1-4/REPORT.md)

This repository archives **18 Lean 4.36.0 projects** (1,335 `.lean` files) developed through an **AI-assisted formalization workflow** against pinned **Mathlib** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`), compiled with `-DwarningAsError=true`, **zero `sorry`**, **zero custom axioms**, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, and independently cross-checked locally via `lean4export` + `nanoda_bin v0.4.32` (`unpermitted_axiom_hard_error: true`).

> **Epistemic Boundary**: Using only the three standard Lean axioms does **not** by itself mean a theorem is unconditional. Throughout this repository we separate:
> 1. **Unconditional formalizations** (zero external literature hypotheses),
> 2. **Layer 1 / Layer 2 splits** where Layer 1 (a 1D Fourier extremal bound) is unconditional and Layer 2 (the arithmetic consequence) takes an explicit Lean hypothesis structure (`*Input`, audited in [`INTERFACE_AUDIT.md`](./INTERFACE_AUDIT.md)), and
> 3. **Hand proofs with partial Lean support** (Pritsker Problem 1.4).
>
> Nothing in this repository claims a proof of the Riemann Hypothesis.

---

## External Code Attribution & Provenance

Several projects build on or adapt upstream open-source Lean formalizations (full license notices are in `LICENSE` and per-project `REPORT.md` files):

| Project | Upstream / Adapted Codebase | Scope of Reuse |
|---|---|---|
| `short-interval-primes` | **SALT** (`jyh/salt`) & **PNT+** (`PrimeNumberTheoremAnd`) | 462 of 481 public declarations come from modules adapting SALT's VK zero-free region and PNT+ helpers. |
| `ingham-zero-density` | **PNT+** (`PrimeNumberTheoremAnd`) | Uses selected explicit-formula / analytic helpers. |
| `pair-correlation-c1` | **Cheolmin Kim** (`cheolminkimresearch86/ep1-upper-bound`, `ep1-lower-bound`, Apache-2.0) | Reuses Kim's Lean 4 formalization of the degree-40 primal witness of **Chirre–Gonçalves–de Laat (2020)** (rigorous endpoint `1.3208` by **Carneiro–Milinovich–Ramos 2023**) and the periodic-measure density framework (full Apache-2.0 `LICENSE`/`NOTICE` in `lean/pair-correlation-c1/notices/`); new contribution is the tighter global dual lower bound. |
| `grh-lean-improvements` | **`lsernau/grh-lean`** (Apache-2.0) | Independent replacements and constant strengthenings targeting upstream helper interfaces. |

---

## 1. Unconditional Classical Theorems (Zero External Hypotheses)

Every theorem in this table is proved in Lean 4 with **zero unformalized literature hypotheses** and only `[propext, Classical.choice, Quot.sound]`.

| # | Milestone | Headline Lean Declaration(s) | Mathematical Statement & Notes | `nanoda_bin` Decls | Directory |
|---:|---|---|---|---:|---|
| 1 | **Matomäki–Radziwiłł (2016, *Annals*) Theorem 1** | `MR2016.theorem_1` | Quantitative short-interval mean-value theorem for all real-valued 1-bounded multiplicative functions $f$ on $[x, x+h]$ ($2 \le h \le X$), with explicit constant $C'=20000$. | 82,089 (0 errors) | [`lean/mr2016-theorem-1/`](./lean/mr2016-theorem-1/) |
| 2 | **Newman's Theorem ($\Lambda \ge 0$, Rodgers–Tao 2020 / Dobner 2020)** | `Newman.realZeroTimes_nonnegative`, `Newman.infinitely_many_nonreal_zeros`, `Newman.nonreal_zero_set_infinite` | For every $t < 0$, $H(t, z)$ has infinitely many non-real zeros (ODE-free proof via vertical Gaussian averages, Bohr phase recurrence, Borel–Carathéodory/Liouville, and Hurwitz transfer). *(The non-vacuous content lives in `realZeroTimes_nonnegative` and `infinitely_many_nonreal_zeros`; `newman_conjecture : 0 ≤ sInf realZeroTimes` is an auxiliary wrapper.)* | 60,225 (0 errors) | [`lean/newman-conjecture/`](./lean/newman-conjecture/) |
| 3 | **Levinson's $\kappa > 1/3$ Theorem (Young 2010)** | `Levinson.proportion_gt_one_third` | $\frac{1}{3} < \liminf_{T\to\infty} N_0(T)/N(T)$ (counted with multiplicity; 23-module formalization via Young's shifted-moment method with $P(u)=u, Q(v)=1-v, R=13/10, \theta=499/1000$). | 70,093 (0 errors) | [`lean/levinson-one-third/`](./lean/levinson-one-third/) |
| 4 | **Ingham Zero-Density Theorem** | `control_ingham_density`, `Fourth.shifted_fourth_moment` | $N(\sigma, T) \ll T^{3(1-\sigma)/(2-\sigma)} (\log T)^5$ for $1/2 \le \sigma \le 1, T \ge 2$, including the shifted fourth moment of $\zeta(1/2+it)$ and Littlewood's formula *(uses PNT+ helpers)*. | 66,949 (0 errors) | [`lean/ingham-zero-density/`](./lean/ingham-zero-density/) |
| 5 | **Short-Interval PNT ($\theta > 5/8$)** | `control_ingham_short_primes` | For every $\theta > 5/8$, $\psi(x+x^\theta)-\psi(x) \sim x^\theta$, and for every $\varepsilon > 0$, $p_{n+1} - p_n \le C p_n^{5/8+\varepsilon}$ *(built largely on SALT + PNT+)*. | 80,749 (0 errors) | [`lean/short-interval-primes/`](./lean/short-interval-primes/) |
| 6 | **Conrey–PRZZ Stage 1 (In Progress)** | `Stage1` (`sum_signed_fibers`, `progression_poisson`, `branch_shift_hasSum`) | Signed shift fiber decomposition, $\gcd$-reduced congruence, arithmetic-progression Poisson summation, and absolute AFE shift resummation. | 57,502 (0 errors) | [`lean/conrey-przz-stage1/`](./lean/conrey-przz-stage1/) |

---

## 2. Unconditional Analytic Counterexamples (Zero External Hypotheses)

- **Directory**: [`lean/rmap-barriers/`](./lean/rmap-barriers/)
- **Declarations**: `RMap.f2_zero` (57,279 decls), `B2.continuous_beurling_counterexample` (48,412 decls), `RLang.continuous_beurling_weil_witness` (50,525 decls) — all 0 `nanoda_bin` errors.
- **Statements**: Kernel-certified off-line zero ($\operatorname{Re}\rho > 2$) of the odd-FE Dirichlet series $f_{\kappa_-}$ ($\kappa_- \approx -3.520$; distinct from classical even Davenport–Heilbronn $f_{\kappa_+}$); continuous positive Beurling prime measure with $\rho = 3/4$; explicit negative Weil quadratic-form witness $Q_{B2.F}(g) = -9/4096 < 0$.

---

## 3. Fourier Extremal Bounds & Quantitative Improvements

> **Important Scope Note**: For items 1–4 below, **Layer 1** (the 1D Fourier extremal bound) is an **unconditional** Lean theorem with zero external hypotheses, whereas **Layer 2** (the RH/GRH arithmetic consequence) is **conditional** on an explicit Lean interface (`*Input`) encoding classical literature theorems (audited 1:1 in [`INTERFACE_AUDIT.md`](./INTERFACE_AUDIT.md)).

### 1. Fourier Extremal $M$ & RH Large Prime-Gap Tail (`163 → 24`, Second Moment $\le 4.5395$)
- **Status**: **Layer 1: Unconditional ($M$) · Layer 2: Conditional on `RiemannHypothesis` + `RHPrimeGapInput`**
- **Directory**: [`lean/rh-prime-gap-tail/`](./lean/rh-prime-gap-tail/) ([`REPORT.md`](./lean/rh-prime-gap-tail/REPORT.md)) — 97 modules, 56,080 `nanoda_bin` decls (0 errors).
- **Layer 1 (Unconditional)**: Over `PrimeTail.Admissible` ($W \in C(\mathbb R)\cap L^1$, $W \ge \mathbf{1}_{[-b,b]}$, $b=(\log 2)/2$, no support/evenness assumptions), `PrimeTail.M_two_sided` proves
  $$7.402109216 \;<\; M \;\le\; 7.44969616587 \;<\; 7.449696166.$$
- **Layer 2 (Conditional)**: Under `RiemannHypothesis` + `RHPrimeGapInput` (encoding the truncated explicit formula, zero-sum bounds, and gap table from P. L. Erdős–Harcos–Kharel–Maga–Mezei–Toroczkai, *Math. Ann.* 388 (2024), *"The sequence of prime gaps is graphic"*, Thm 1.8/1.9/2.3 & §5, where 163 was an unoptimized convenience constant), `PrimeTail.uniform_tail` proves $\sum_{x\le p_n\le 2x,\,d_n\ge N} d_n < 24x(\log x)^2/N$ for all $x \ge 2, N > 0$, and `PrimeTail.second_moment_limsup` proves $\limsup \sum_{p_n\le X} d_n^2 / (X\log^3 X) \le 4.5395$.

### 2. CMQR Fourier Extremal Series ($D(1/2), D(3), D(1/3), D(1/4)$)
- **Status**: **Layer 1: Unconditional ($D(k)$) · Layer 2: Conditional on `*ExplicitInput`**
- **Directory**: [`lean/cmqr-extremal-series/`](./lean/cmqr-extremal-series/) ([`REPORT.md`](./lean/cmqr-extremal-series/REPORT.md)) — 84 modules (`half/` 46, `series/` 38), 52,551 / 52,271 / 52,866 `nanoda_bin` decls (0 errors).
- **Layer 1 (Unconditional)**: Over the full CMQR $L^1$ space (`CMQR.Admissible`), strictly tightens both primal and dual endpoints of Carneiro–Milinovich–Quesada-Herrera–Ramos (2024, `arXiv:2404.08380`, Thm 5):
  - $0.6624 < D(1/2) < 0.664360599$ (`CMQR.D_half_two_sided`)
  - $0.886431 < D(3) < 0.886591$ (`CMQR.D_three_two_sided`, width $0.000160$)
  - $0.605844 < D(1/3) < 0.609480801$ (`CMQR.D_third_two_sided`)
  - $0.568770 < D(1/4) < 0.572409190$ (`CMQR.D_quarter_two_sided`)
- **Layer 2 (Conditional)**: `GRHExplicitInput`, `APExplicitInput`, `Order4ExplicitInput`, `Order5ExplicitInput` directly encode the `limsup ≤ D(k)` conclusions of CMQR Thm 3 & 6; the Lean-verified content is Layer 1.

### 3. Global Dual Lower Bound for the Simple-Zeros Pair Correlation Constant $C_1$
- **Status**: **Layer 1: Unconditional ($C_1$) · Layer 2: Conditional on `RiemannHypothesis → MontgomeryInput`**
- **Directory**: [`lean/pair-correlation-c1/`](./lean/pair-correlation-c1/) ([`REPORT.md`](./lean/pair-correlation-c1/REPORT.md)) — 232 modules, 60,296 `nanoda_bin` decls (0 errors).
- **Layer 1 (Unconditional)**: Over `W10EPDensity.Admissible`, `PairCorrelation.C1_two_sided` proves
  $$\frac{37187504835399}{28160000000000} \;\le\; C_1 \;<\; \frac{13208}{10000} \qquad (1.3205790069\ldots \le C_1 < 1.3208),$$
  and `PairCorrelation.method_ceiling` proves $2 - C_1 < 0.679420993062$. The primal upper bound reuses Cheolmin Kim's Apache-2.0 Lean formalization of the degree-40 witness of Chirre–Gonçalves–de Laat (2020) and the `1.3208` endpoint of Carneiro–Milinovich–Ramos (2023); the new contribution is the tighter global dual lower bound.
- **Layer 2 (Conditional)**: `PairCorrelation.RH_simple` transfers `RiemannHypothesis → MontgomeryInput` to $m_1 \ge 2 - C_1 > 0.6792$.

### 4. Two-Sided Unconditional Bounds for $1/\mathcal{C}^+(4)$ & RH Short-Interval Primes
- **Status**: **Layer 1: Unconditional ($1/\mathcal{C}^+(4)$) · Layer 2: Conditional on `RiemannHypothesis` + `MalkoInput` + `FiniteData`**
- **Directory**: [`lean/fourier-extremal-cplus4/`](./lean/fourier-extremal-cplus4/) ([`REPORT.md`](./lean/fourier-extremal-cplus4/REPORT.md)) — 289 modules (`upper/` 83, `dual/` 206), 59,518 / 88,548 `nanoda_bin` decls (0 errors).
- **Layer 1 (Unconditional)**: `SplineGap.Dual.unconditionalTwoSided` proves $0.85104 < 1/\mathcal{C}^+(4) < 0.8510511196544499$ (pinning down the global optimum within $1.112 \times 10^{-5}$ via a periodic piecewise-linear $\times \operatorname{sinc}$ dual and a 14-fold B-spline primal witness).
- **Layer 2 (Conditional)**: `SplineGap.primeInterval` connects the upper bound to $\exists p \in (x, x + 0.8510511196544499\sqrt{x}\log x]$ for $x \ge 4$ under explicit hypotheses.

### 5. Short-Interval Cubefree Integers (Kumchev et al. Theorems 2–4)
- **Status**: **Unconditional Lean 4 + `nanoda_bin` formalization (zero external hypotheses)**
- **Directory**: [`lean/cubefree-short-intervals/`](./lean/cubefree-short-intervals/) ([`REPORT.md`](./lean/cubefree-short-intervals/REPORT.md)) — 148 modules, 52,293 / 47,482 `nanoda_bin` decls (0 errors).
- **Mathematical Statement**:
  - **All-$x \ge 2$ characterization** (`Cubefree.cubefree_short_interval_iff`): $(x, x + C x^{1/7}\log x]$ contains a cubefree integer for all $x \ge 2$ iff $C \ge (2^{1/7}\log 2)^{-1} \approx 1.306683$ *(the necessity is governed by the small-$x$ endpoint $x=2$)*.
  - **Large-$x$ thresholds**: $C = 1$ for $\log x \ge 200$ (`one_from_200`), $C = 1/2$ for $\log x \ge 675$ (`half_from_675`), and $C = 33/100$ for $\log x \ge 10^6$ (`third_above_million`), tightening the unoptimized thresholds ($\log x \ge 2300, 75000$) in Kumchev et al. Theorem 4.

### 6. Pritsker (2005) Problem 1.4 / Baratchart et al. (2006) Question 8.1
- **Status**: **Hand proof complete (`REPORT.md`) · Partial Lean 4 support (weighted capacity $c_w$ is NOT defined in Lean)**
- **Directory**: [`lean/pritsker-problem-1-4/`](./lean/pritsker-problem-1-4/) ([`REPORT.md`](./lean/pritsker-problem-1-4/REPORT.md)) — 2 modules, 51,156 / 57,630 `nanoda_bin` decls (0 errors) + `verify_numeric.py`.
- **Exact Scope**: The full mathematical resolution of Pritsker (2005, *Canad. J. Math.* 57(5), Problem 1.4) — showing $\max_w B(w) = B(w_*) \in (0.9903591821, 0.9903591823)$ at $w_*(x) = [x(1-x)]^{u_*/2}$ — lives in the **hand proof** in `REPORT.md`. In Lean, weighted capacity $c_w$ is not formalized (`V_w` is a free real parameter, `h_var` is a hypothesis, and `pritsker_jacobi_attainment` is definitional `rfl`); Lean certifies the algebraic endpoint reduction (`int_poly_potential_bound_all`), unconditional existence of $u_* \in [3/8, 2/5]$ (`exists_optimal_u_star`), and the real harmonic maximum principle (`h_max_of_harmonic_max_principle`).

---

## 4. Helper Improvements for `lsernau/grh-lean` (Unconditional)

- **Directory**: [`lean/grh-lean-improvements/`](./lean/grh-lean-improvements/) ([`REPORT.md`](./lean/grh-lean-improvements/REPORT.md))

| Module | Upstream Target | Improvement | `nanoda_bin` Decls |
|---|---|---|---:|
| [`PositiveTypeBypass.lean`](./lean/grh-lean-improvements/PositiveTypeBypass.lean) | `PositiveType.card_mul_sum_det_eq_zero_le` | Removes `AddChar`, finite Fourier, `EuclideanSpace`, and `TensorProduct` via subspace intersection + positive-definite Cauchy–Schwarz. | 36,722 (0 errors) |
| [`FewTranslatesBypass.lean`](./lean/grh-lean-improvements/FewTranslatesBypass.lean) | `New.isSpread_of_second_moment` | Tightens spread threshold from $\frac{1+\alpha+3\varepsilon}{2}$ to $\varepsilon + \min\bigl(\sqrt{\alpha(1+\varepsilon)},\, \alpha + \sqrt{3\alpha\varepsilon}\bigr)$. | 35,726 (0 errors) |
| [`TwoStageGreedy.lean`](./lean/grh-lean-improvements/TwoStageGreedy.lean) | Greedy covering step in `FewTranslates.lean` | Tightens leading constant `5/2 → 3/2` ($\delta=16\varepsilon$) and `5/2 → 1` (Poincaré regime). | 36,060 (0 errors) |

---

## Verification & Reproducibility

All 18 projects are registered in [`scripts/verify_all.py`](./scripts/verify_all.py) and run in parallel matrix jobs in [`.github/workflows/ci.yml`](./.github/workflows/ci.yml) (uploading full verification logs as CI artifacts). Note that `lakefile.toml` currently exposes `Newman` as a Lake library, while the remaining 17 projects are compiled in isolated build directories by `scripts/verify_all.py` to avoid module-name collisions.

```bash
# 1. Verify SHA-256 checksums of all 1,335 Lean source files
sha256sum -c VERIFIED_CACHE.sha256   # macOS: shasum -a 256 -c VERIFIED_CACHE.sha256

# 2. Fetch pinned Mathlib cache (Lean 4.36.0)
lake exe cache get

# 3. Static soundness scan (0 sorry/axiom/native_decide/etc.)
sh scripts/static_scan.sh

# 4. Verify selected project(s) with automatic dependency resolution & #print axioms check
python3 scripts/verify_all.py newman mr2016
# Or verify all 18 projects:
sh scripts/verify_all.sh

# 5. Run exact rational interval check for Pritsker Problem 1.4
python3 -I -O lean/pritsker-problem-1-4/verify_numeric.py
```

---

## License

Original Lean 4 formalizations and scripts in this repository are released under the **MIT License** (see [`LICENSE`](./LICENSE)). Modules adapting upstream open-source Lean code (SALT, PNT+, Kim, `lsernau/grh-lean`) retain their respective upstream MIT / Apache-2.0 notices.

# Analytic Number Theory in Lean 4 + `nanoda_bin`: Problem-by-Problem Archive

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![nanoda_bin](https://img.shields.io/badge/Kernel%20Cross--Check-nanoda__bin%20v0.4.32-brightgreen.svg)](https://github.com/ammkrn/nanoda_lib)
[![Axioms](https://img.shields.io/badge/Axioms-propext%20%7C%20Classical.choice%20%7C%20Quot.sound-success.svg)](#verification-standards--reproducibility)
[![License: MIT / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2B%20Apache--2.0-yellow.svg)](#license)

[한국어 README (README.ko.md)](./README.ko.md) · [Pritsker Problem 1.4 Report](./lean/pritsker-problem-1-4/REPORT.md) · [RH Barrier Map](./rh-barrier-map/OVERVIEW.md)

This repository organizes Lean 4 formalizations, quantitative improvements, and obstruction analyses in analytic number theory **by problem and verification status**. Every Lean module is compiled against **Lean 4.36.0** (`leanprover/lean4:v4.36.0`) and **Mathlib** (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with `-DwarningAsError=true`, **zero `sorry`**, **zero custom axioms**, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, and independent kernel cross-checking via `lean4export` + `nanoda_bin v0.4.32` (`unpermitted_axiom_hard_error: true`).

> **Epistemic Boundary**: Each category below explicitly distinguishes **unconditional machine-checked theorems** (zero unformalized literature hypotheses) from **conditional Lean reductions paired with hand-proved analytic inputs**, **exact rational interval checks**, and **non-formal hand/numerical obstruction analyses**. Nothing in this repository claims a proof of the Riemann Hypothesis.

---

## Category A — New Results (Open Problems & Explicit Improvements)

### 1. RH Large Prime Gaps Tail Constant (`163 → 24`), Second Moment ($\le 4.5395$), & Fourier Extremal $M$
- **Status**: **100% Unconditional Lean 4 + `nanoda_bin` two-sided theorem for $M$ (zero external inputs) + RH-conditional prime-gap tail & second moment (explicit `RHPrimeGapInput`) · Publication priority unconfirmed**
- **Directory**: [`lean/rh-prime-gap-tail/`](./lean/rh-prime-gap-tail/) ([`REPORT.md`](./lean/rh-prime-gap-tail/REPORT.md))
- **Mathematical Statement**:
  - **Unconditional two-sided Fourier extremal bound** (`PrimeTail.M_two_sided`): For $b=(\log 2)/2$, $F_W(t)=\int_{\mathbb R} W(u)e^{-itu}\,du$, and $M=\inf_{W\ge \mathbf{1}_{[-b,b]}} \sup_t (6+t^2)|F_W(t)|$ over all continuous $W \in L^1(\mathbb{R})$ with finite cost (no support/evenness assumptions),
    $$7.402109216 \;<\; M \;\le\; 7.44969616587 \;<\; 7.449696166.$$
  - **RH-conditional large prime-gap tail** (`PrimeTail.uniform_tail`): Under `RiemannHypothesis` and `RHPrimeGapInput`, for all real $x \ge 2$ and $N > 0$,
    $$\sum_{\substack{x \le p_n \le 2x \\ d_n \ge N}} d_n \;<\; \frac{24\,x(\log x)^2}{N},$$
    improving the constant **163** in Erdős et al. (*Math. Ann.* 388, Theorem 1.8) to **24** (**85.3% reduction**) via a Haar-weighted $(x/y)^2$ substitution $u=\log(y/x)$ and verified finite prime chain for $2 \le x \le 10^4$.
  - **RH-conditional second moment** (`PrimeTail.second_moment_limsup`): $\limsup_{X\to\infty} \frac{1}{X(\log X)^3}\sum_{p_n \le X} d_n^2 \le 4.5395 < 4.54$.
- **Exact Lean 4 + `nanoda_bin` Scope**:
  - **97 Lean 4 modules** (`src/`) compiled with `-DwarningAsError=true -DautoImplicit=false`, 0 forbidden constructs, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, **56,080 decls, 0 `nanoda_bin` errors** (311 public theorems).

### 2. Two-Sided Unconditional CMQR Fourier Extremal Records for GRH Non-Residues & Least Primes in AP
- **Status**: **100% Unconditional Lean 4 + `nanoda_bin` two-sided theorems (zero external inputs for $D(k)$) + GRH-conditional arithmetic bridge (explicit interfaces) · Publication priority unconfirmed**
- **Directory**: [`lean/cmqr-extremal-series/`](./lean/cmqr-extremal-series/) ([`REPORT.md`](./lean/cmqr-extremal-series/REPORT.md))
- **Mathematical Statement**:
  - **Unconditional two-sided bounds** over the full CMQR $L^1$ space (`CMQR.Admissible`, no support/evenness restrictions), strictly improving **both** primal and dual endpoints of Carneiro–Milinovich–Quesada-Herrera–Ramos (2024, `arXiv:2404.08380`, Theorem 5) across four parameters:
    - **Cubic non-residue ($k=1/2$, `CMQR.D_half_two_sided`)**: $0.6624 < D(1/2) < 0.664360599$ (width $0.001961$; primal $-0.006270$, dual $+0.002277$).
    - **Least prime in arithmetic progressions ($k=3$, `CMQR.D_three_two_sided`)**: $0.886431 < D(3) < 0.886591$ (width **$0.000160$**; primal $-0.002030$, dual $+0.000451$).
    - **Quartic & quintic non-residues ($k=1/3, 1/4$, `CMQR.D_third_two_sided`, `CMQR.D_quarter_two_sided`)**: $0.605844 < D(1/3) < 0.609480801$ and $0.568770 < D(1/4) < 0.572409190$.
  - **GRH-conditional arithmetic consequences** (`CMQR.cubicNonresidue`, `CMQR.leastPrimeSeries`, `CMQR.quarticNonresidue`, `CMQR.quinticNonresidue`): Under explicit CMQR Theorems 3 & 6 interfaces (`GRHExplicitInput`, `APExplicitInput`, `Order4ExplicitInput`, `Order5ExplicitInput`), yields $\limsup n_\chi/(\log q)^2 < 0.664360599$ (order 3), $< 0.609480801$ (order 4), $< 0.572409190$ (order 5), and $\limsup p(a,q)/(\varphi(q)\log q)^2 < 0.886591$.
- **Exact Lean 4 + `nanoda_bin` Scope**:
  - **84 Lean 4 modules** (46 in `half/`, 38 incremental in `series/`) compiled with `-DwarningAsError=true -DautoImplicit=false`, 0 forbidden constructs, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`.
  - `half/` (**52,551 / 52,271 decls, 0 `nanoda_bin` errors**, 143 public theorems), `series/` (**52,866 decls, 0 `nanoda_bin` errors**, 146 public theorems).

### 3. Global Dual Lower Bound & Two-Sided Theorem for the RH Simple-Zeros Pair Correlation Constant $C_1$
- **Status**: **100% Unconditional Lean 4 + `nanoda_bin` two-sided theorem (zero external inputs for $C_1$) + RH-conditional transfer (explicit `MontgomeryInput`) · Publication priority unconfirmed**
- **Directory**: [`lean/pair-correlation-c1/`](./lean/pair-correlation-c1/) ([`REPORT.md`](./lean/pair-correlation-c1/REPORT.md))
- **Mathematical Statement**:
  - **Unconditional two-sided bound** (`PairCorrelation.C1_two_sided`) over the full real admissible class $\mathcal{A}_1$ (`W10EPDensity.Admissible`, no extra smoothness/support assumptions):
    $$\frac{37187504835399}{28160000000000} \;\le\; C_1 \;<\; \frac{13208}{10000} \qquad (1.3205790069\ldots \le C_1 < 1.3208).$$
    Improves Kim's global dual lower bound (`1.3200964896831`) by $+0.000482517$, reducing the two-sided width by **68.6%** (to $< 0.0002210$), and certifies unconditionally the single-test-function EP1 ceiling `PairCorrelation.method_ceiling` ($2 - C_1 < 0.679420993062$).
  - **RH-conditional transfer** (`PairCorrelation.RH_simple`): Proves $2N(T)-N^*(T)\le N_s(T)$ for actual `riemannZeta` zero multiplicities and derives $m_1 \ge 2 - C_1 > 0.6792$ under explicit `RiemannHypothesis` and `RiemannHypothesis → MontgomeryInput`.
- **Exact Lean 4 + `nanoda_bin` Scope**:
  - **232 Lean 4 modules** (`src/`) compiled with `-DwarningAsError=true -DautoImplicit=false`, 0 forbidden constructs, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`, **60,296 decls, 0 `nanoda_bin` errors** (903 public theorems).

### 4. Two-Sided Unconditional Fourier Extremal Bounds for $1/\mathcal{C}^+(4)$ & RH Short-Interval Primes
- **Status**: **100% Unconditional Lean 4 + `nanoda_bin` two-sided theorem (zero external inputs for $1/\mathcal{C}^+(4)$) + RH-conditional prime-interval bridge (explicit hypotheses) · Publication priority unconfirmed**
- **Directory**: [`lean/fourier-extremal-cplus4/`](./lean/fourier-extremal-cplus4/) ([`REPORT.md`](./lean/fourier-extremal-cplus4/REPORT.md))
- **Mathematical Statement**:
  - **Unconditional two-sided bound** (`SplineGap.Dual.unconditionalTwoSided`): For the Carneiro–Milinovich–Soundararajan Fourier extremal constant $\mathcal{C}^+(4)$ (`SplineGap.Cplus4`),
    $$0.85104 \;<\; \frac{1}{\mathcal{C}^+(4)} \;<\; 0.8510511196544499.$$
    The upper bound (`SplineGap.unconditional`, via a 14-fold B-spline $B_{14}$ witness with 157 rational coefficients) improves F. Malko's 2026-11-26 bound (`0.851051124384193`) by **$4.7297431 \times 10^{-9}$**, while the global dual lower bound (`5319/6250 = 0.85104`, via periodic piecewise-linear $\times \operatorname{sinc}(x/L)$ duality and Gaussian approximate identity) pins down the global optimum across all admissible functions to within $1.112 \times 10^{-5}$.
  - **RH-conditional prime interval** (`SplineGap.primeInterval`): Under explicit hypotheses (`RiemannHypothesis`, `MalkoInput`, `FiniteData`), every real $x \ge 4$ satisfies $\exists p\ \text{prime},\ x < p \le x + 0.8510511196544499\sqrt{x}\log x$ (with witness derivative norms and $x \ge 2\times 10^{18}$ margin $> 1.0808$ proved unconditionally in Lean).
- **Exact Lean 4 + `nanoda_bin` Scope**:
  - **289 Lean 4 modules** (83 in `upper/`, 206 in `dual/`) compiled with `-DwarningAsError=true -DautoImplicit=false`, 0 forbidden constructs, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`.
  - `upper/` (**59,518 decls, 0 `nanoda_bin` errors**, 557 public theorems), `dual/` (**88,548 decls, 0 `nanoda_bin` errors**, 241 public theorems).

### 5. Optimal Short-Interval Cubefree Theorem & Large-$x$ Threshold Improvements (Kumchev et al. Theorems 2 & 3)
- **Status**: **100% Unconditional Lean 4 + `nanoda_bin` formalization (zero unformalized inputs) · Publication priority unconfirmed**
- **Directory**: [`lean/cubefree-short-intervals/`](./lean/cubefree-short-intervals/) ([`REPORT.md`](./lean/cubefree-short-intervals/REPORT.md))
- **Mathematical Statement**:
  - **Optimal all-$x \ge 2$ threshold** (`Cubefree.cubefree_short_interval_iff`): For every real $C$, the interval $(x, x + C x^{1/7}\log x]$ contains a cubefree integer for all real $x \ge 2$ **if and only if**
    $$C \ge \frac{1}{2^{1/7}\log 2} = 1.3066830388\ldots$$
    (tightening $C=5$ in Kumchev et al. Theorem 2 to the exact sharp threshold).
  - **Improved large-$x$ thresholds**: $C = 1$ for $\log x \ge 200$ (`Cubefree.Improved.one_from_200`, vs. $2300$), $C = 1/2$ for $\log x \ge 675$ (`Cubefree.Improved.half_from_675`, vs. $75{,}000$), and $C = 33/100$ for $\log x \ge 10^6$ (`Cubefree.Improved.third_above_million`).
- **Exact Lean 4 + `nanoda_bin` Scope**:
  - **148 Lean 4 modules** compiled with `-DwarningAsError=true -DautoImplicit=false`, 0 forbidden constructs, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]`.
  - `OptimalCubefree` (**52,293 decls, 0 `nanoda_bin` errors**), `ImprovedCubefree` / `TailCases` (**47,482 decls, 0 `nanoda_bin` errors**).

### 6. Pritsker (2005) Problem 1.4 / Baratchart et al. (2006) Question 8.1
- **Status**: **Hand proof complete · Partial Lean 4 + `nanoda_bin` formalization (analytic inputs explicit) · Publication priority unconfirmed**
- **Directory**: [`lean/pritsker-problem-1-4/`](./lean/pritsker-problem-1-4/) ([`REPORT.md`](./lean/pritsker-problem-1-4/REPORT.md))
- **Mathematical Statement**: For all integer polynomial-type weights $w(x) = \prod_{i=1}^k |Q_i(x)|^{a_i}$ on $[0,1]$ ($0 \ne Q_i \in \mathbb{Z}[x]$, $\deg Q_i \le m_i$, $a_i > 0$, $\alpha = \sum a_i m_i$) and weighted capacity $c_w = \exp(-V_w)$,
  $$\max_w B(w) = B(w_*), \qquad B(w) := \frac{-2\log c_w}{4\alpha + 3}, \qquad 0.9903591821 < \max_w B(w) < 0.9903591823,$$
  attained by the symmetric Jacobi weight $w_*(x) = [x(1-x)]^{u_*/2}$ ($0.391911620 < u_* < 0.391911621$). As an immediate corollary, this gives a direct potential-theoretic proof of Pritsker eq. (1.14) ($B(w) < 1$) independent of Littlewood's oscillation theorem.
- **Exact Lean 4 + `nanoda_bin` Scope**:
  - `PritskerProblem14.lean` (**51,156 decls, 0 typechecker errors**): algebraic reduction via $|R(0)R(1)| \ge 1$ & endpoint factoring (`int_poly_potential_bound_all`), closed-form Selberg/Jacobi energy properties, unconditional rational witness at $u = 2/5$ (`rational_witness_two_fifths`), and conditional bounds (`pritsker_sup_lt_one_rational_witness`, `pritsker_problem_1_4_global_max`).
  - `PritskerProblem14Full.lean` (**57,630 decls, 0 typechecker errors**): unconditional existence of $u_* \in [3/8, 2/5]$ (`exists_optimal_u_star`), non-vacuous real harmonic maximum principle (`h_max_of_harmonic_max_principle`), conditional combined global bound (`pritsker_problem_1_4_upgraded`), and degree/definitional identity for the explicit Jacobi formula (`pritsker_jacobi_attainment`).
  - `verify_numeric.py`: zero-dependency exact rational `Fraction` interval check with outward-rounded printing.
  - **Remaining hand-proved analytic inputs**: Saff–Totik variational inequality `h_var`, Frostman/Jacobi equilibrium potential properties (`hH_cont`, `hH_harm`, `hH_on_S`, boundary limits, $U(0)=U(1)=e_{\mathrm{jac}}(u_*)$), `polyScore`–integral bridge, and $V(u_*) = -\log c_{w_*}$. See [`REPORT.md`](./lean/pritsker-problem-1-4/REPORT.md) for the full line-by-line boundary table.

---

## Category B — Improvements to Existing Lean Formalizations (`lsernau/grh-lean`)

Internal tool-weakening and quantitative strengthenings targeting theorem interfaces from [`lsernau/grh-lean`](https://github.com/lsernau/grh-lean) (Apache-2.0). These modules are **100% unconditional Lean 4 + `nanoda_bin` theorems** (zero unformalized hypotheses) and do not alter the top-level RH/GRH statement.

- **Directory**: [`lean/grh-lean-improvements/`](./lean/grh-lean-improvements/) ([`REPORT.md`](./lean/grh-lean-improvements/REPORT.md))

| Module | Upstream Target | Improvement | `nanoda_bin v0.4.32` Decls |
|---|---|---|---:|
| [`PositiveTypeBypass.lean`](./lean/grh-lean-improvements/PositiveTypeBypass.lean) | `PositiveType.card_mul_sum_det_eq_zero_le` | Removes primitive `AddChar`, finite Fourier, `EuclideanSpace`, and `TensorProduct` via subspace intersection + positive-definite Cauchy–Schwarz (same statement as upstream, manually compared). | 36,722 (0 errors) |
| [`FewTranslatesBypass.lean`](./lean/grh-lean-improvements/FewTranslatesBypass.lean) | `New.isSpread_of_second_moment` | Tightens spread threshold from $\frac{1+\alpha+3\varepsilon}{2}$ to $\varepsilon + \min\bigl(\sqrt{\alpha(1+\varepsilon)},\, \alpha + \sqrt{3\alpha\varepsilon}\bigr)$ (sharp $\alpha$ at $\varepsilon=0$) + drop-in corollary & sharpness witness. | 35,726 (0 errors) |
| [`TwoStageGreedy.lean`](./lean/grh-lean-improvements/TwoStageGreedy.lean) | Greedy covering step in `FewTranslates.lean` | Two-stage greedy covering tightening leading constant `5/2 → 3/2` ($\delta=16\varepsilon$) and `5/2 → 1` (Poincaré $\varepsilon=9/b^4, \delta=2/b^2$) + `@`-order compatible wrapper. | 36,060 (0 errors) |

---

## Category C — Classical Theorems (Unconditional Lean 4 + `nanoda_bin`)

Every milestone below is a **100% unconditional Lean 4 + `nanoda_bin` formalization** with **zero unformalized literature hypotheses** and only `[propext, Classical.choice, Quot.sound]`.

| # | Milestone | Key Lean Declaration(s) | Mathematical Statement | `nanoda_bin v0.4.32` Checked Decls | Directory |
|---:|---|---|---|---:|---|
| 1 | **Newman's Theorem ($\Lambda \ge 0$)** | `Newman.infinitely_many_nonreal_zeros`, `Newman.nonreal_zero_set_infinite`, `Newman.realZeroTimes_nonnegative`, `Newman.newman_conjecture` | For every $t < 0$, $H(t, z)$ has infinitely many non-real zeros (ODE-free proof via vertical Gaussian averages, Bohr phase recurrence, Borel–Carathéodory/Liouville, and Hurwitz transfer). *(Non-vacuous content is in `realZeroTimes_nonnegative` and `infinitely_many_nonreal_zeros`.)* | 60,225 (0 errors) | [`lean/newman-conjecture/`](./lean/newman-conjecture/) |
| 2 | **Levinson's $\kappa > 1/3$ Theorem (Young 2010)** | `Levinson.proportion_gt_one_third` | $\frac{1}{3} < \liminf_{T\to\infty} N_0(T)/N(T)$ (counted with multiplicity; 23-module formalization via Young's shifted-moment method with $P(u)=u, Q(v)=1-v, R=13/10, \theta=499/1000$). | 70,093 (43 exported decls, 0 errors) | [`lean/levinson-one-third/`](./lean/levinson-one-third/) |
| 3 | **Matomäki–Radziwiłł (2016, *Annals*) Theorem 1** | `MR2016.theorem_1` | Quantitative short-interval mean-value theorem for all real-valued 1-bounded multiplicative functions $f$ on $[x, x+h]$ ($2 \le h \le X$), with explicit constant $C'=20000$. | 82,089 (sole) / 82,093 (36 roots) | [`lean/mr2016-theorem-1/`](./lean/mr2016-theorem-1/) |
| 4 | **Ingham Zero-Density Theorem** | `control_ingham_density`, `Fourth.shifted_fourth_moment` | $N(\sigma, T) \ll T^{3(1-\sigma)/(2-\sigma)} (\log T)^5$ for $1/2 \le \sigma \le 1, T \ge 2$ (multiplicity sums over arbitrary finite zero sets), including the shifted fourth moment of $\zeta(1/2+it)$ and Littlewood's formula. | 66,949 (0 errors) | [`lean/ingham-zero-density/`](./lean/ingham-zero-density/) |
| 5 | **Short-Interval PNT ($\theta > 5/8$)** | `control_ingham_short_primes` | For every $\theta > 5/8$, $\psi(x+x^\theta)-\psi(x) \sim x^\theta$, and for every $\varepsilon > 0$, $p_{n+1} - p_n \le C p_n^{5/8+\varepsilon}$ (Weyl subconvexity, Weyl zero-density, VK zero-free region). | 80,749 (0 errors) | [`lean/short-interval-primes/`](./lean/short-interval-primes/) |
| 6 | **Conrey–PRZZ Stage 1 (In Progress)** | `Stage1` (`sum_signed_fibers`, `progression_poisson`, `branch_shift_hasSum`) | Signed shift fiber decomposition, $\gcd$-reduced congruence, arithmetic-progression Poisson summation, and absolute AFE shift resummation toward $\kappa > 2/5$. | 57,502 (0 errors) | [`lean/conrey-przz-stage1/`](./lean/conrey-przz-stage1/) |

---

## Category D — RH Barrier Certifications & Obstruction Map

### D-1. Kernel-Certified Barrier Counterexamples (Unconditional Lean 4 + `nanoda_bin`)
- **Directory**: [`lean/rmap-barriers/`](./lean/rmap-barriers/)
- **Declarations**: `RMap.f2_zero` (57,279 decls), `B2.continuous_beurling_counterexample` (48,412 decls), `RLang.continuous_beurling_weil_witness` (50,525 decls) — all 0 errors.
- **Scope**: Off-line zero ($\operatorname{Re}\rho > 2$) of the odd-FE series $f_{\kappa_-}$ ($\kappa_- \approx -3.520$; distinct from classical even Davenport–Heilbronn $f_{\kappa_+}$); continuous positive Beurling prime measure with $\rho = 3/4$; explicit negative Weil witness $Q_{B2.F}(g) = -9/4096 < 0$. *(Note: `RLang.Q` uses `finsum` and is valid only for finite-divisor witnesses like `B2.F`, not $\zeta$.)*

### D-2. Non-Formal RH Obstruction Map (Hand Proofs & Numerical Kill-Tests)
> **Scope Note**: The documents in `rh-barrier-map/` are **hand analyses and numerical kill-tests (not formal Lean theorems)**. "Excluded" means that specific tested constructions failed their kill-tests.

- **45-Path Barrier Map & 8 Deep-Chains** ([`rh-barrier-map/OVERVIEW.md`](./rh-barrier-map/OVERVIEW.md)): Classical positivity, origin Jensen, Kuznetsov multi-averages, Weil variational flow, $\mathrm{GL}_2$ Eisenstein & Zagier toroidal Krein spaces, Connes–Consani prolate & $S$-adelic Sonin spaces, holomorphic modular cusp-form families, and integrality/Frobenius rank collapse (`Meta-Gap 1`).
- **10-Round Independent Gate Sweep (`G0`–`Gυ`)** ([`rh-barrier-map/independent-gates-G0-Gupsilon/SUMMARY.md`](./rh-barrier-map/independent-gates-G0-Gupsilon/SUMMARY.md)): Summary of 25 additional tested gates + 2 moonshot families and 7 recurring structural obstructions.

---

## Verification Standards & Reproducibility

All Lean 4 modules in this repository satisfy:
1. **Strict compilation**: `lean -DwarningAsError=true` (0 errors, 0 warnings).
2. **Static soundness scan**: 0 occurrences of `axiom`, `sorry`, `admit`, `opaque`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `extern`, `trustCompiler`.
3. **Axiom audit**: `#print axioms` on every public declaration is a subset of `[propext, Classical.choice, Quot.sound]`.
4. **Independent kernel cross-check**: `lean4export` + `nanoda_bin v0.4.32` with [`nanoda.json`](./nanoda.json) (`unpermitted_axiom_hard_error: true`, 0 typechecker errors). Binary `.olean` and large `.ndjson` export streams are intentionally omitted from Git; source SHA-256 hashes and reproduction scripts are included instead.

### Quick Verification
```bash
# 1. Verify SHA-256 checksums of all Lean source files
sha256sum -c VERIFIED_CACHE.sha256   # macOS: shasum -a 256 -c VERIFIED_CACHE.sha256

# 2. Fetch pinned Mathlib cache (Lean 4.36.0) & build default Lake target (Newman)
lake exe cache get
lake build

# 3. Run static soundness scan + isolated multi-project build & #print axioms check
sh scripts/verify_all.sh

# 4. Run exact rational interval check for Pritsker Problem 1.4
python3 -I -O lean/pritsker-problem-1-4/verify_numeric.py
```

> **Reproducibility Note**: `scripts/verify_all.sh` (calling `scripts/verify_all.py`) is the single canonical, runnable verifier for all projects in this repository. Legacy per-run `env.sh`, `replay.sh`, and `verify.sh` scripts inside `lean/` subdirectories are **archival records from the original workspace layout and are not directly runnable**.

---

## License
Original repository code, scripts, and documentation are released under the [MIT License](./LICENSE). Adapted or interface-targeting external Lean modules (`lean/ingham-zero-density/stages1-5/`, 55 Salt-derived files in `lean/short-interval-primes/`, and `lean/grh-lean-improvements/` targeting `lsernau/grh-lean`) retain upstream **Apache-2.0** license compliance; see [`lean/ingham-zero-density/stages1-5/licenses/`](./lean/ingham-zero-density/stages1-5/licenses/) and [`lean/grh-lean-improvements/LICENSE`](./lean/grh-lean-improvements/LICENSE).

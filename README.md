# Analytic Number Theory in Lean 4

[![Verify Lean 4 Proofs](https://github.com/Feynman0719/analytic-number-theory-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/Feynman0719/analytic-number-theory-lean4/actions/workflows/ci.yml)
[![License: MIT / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2B%20Apache--2.0-yellow.svg)](#license)

[한국어 README](./README.ko.md) · [**`Statements.lean`** (Mathlib-only definitions & statements)](./Statements.lean) · [Conditional Interface Audit](./INTERFACE_AUDIT.md)

Lean 4 formalizations of four landmark theorems in analytic number theory — **Matomäki–Radziwiłł (2016) Theorem 1**, **Newman's conjecture ($\Lambda \ge 0$)**, **Levinson's $\kappa > 1/3$ theorem**, and **Ingham's zero-density theorem** — all **unconditional** (zero external literature hypotheses) and using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Theorem | Main Lean Declaration | Statement Summary | Directory |
|---|---|---|---|
| **Matomäki–Radziwiłł (2016, *Annals*) Thm 1** | `MR2016.theorem_1` | Quantitative bound on exceptional integer starting points for bounded multiplicative functions. | [`lean/mr2016-theorem-1/`](./lean/mr2016-theorem-1/) |
| **Newman's conjecture $\Lambda \ge 0$** (Rodgers–Tao 2020 / Dobner 2021) | `Newman.realZeroTimes_nonnegative`, `Newman.infinitely_many_nonreal_zeros` | For every $t < 0$, $H(t, z)$ has infinitely many non-real zeros (ODE-free proof; no prior Lean formalization found in Mathlib/PNT+/SALT as of 2026-12) | [`lean/newman-conjecture/`](./lean/newman-conjecture/) |
| **Levinson's $\kappa > 1/3$** (Young 2010) | `Levinson.proportion_gt_one_third` | $\frac{1}{3} < \liminf_{T\to\infty} N_0(T)/N(T)$ (counted with multiplicity, via Young's shifted moments) | [`lean/levinson-one-third/`](./lean/levinson-one-third/) |
| **Ingham zero-density** | `control_ingham_density` | $N(\sigma, T) \ll T^{3(1-\sigma)/(2-\sigma)}(\log T)^5$ for $\frac{1}{2} \le \sigma \le 1, T \ge 2$ (includes a shifted fourth-moment estimate) | [`lean/ingham-zero-density/`](./lean/ingham-zero-density/) |

> **Review & Provenance Notice**: Built with an **AI-assisted formalization workflow** (Lean 4.36.0 + Mathlib `fc4f59e5` + independent local cross-check via `lean4export` and `nanoda_bin v0.4.32`). Proofs are checked by the Lean kernel, but **theorem statements and literature interfaces have not yet been reviewed by a human expert** — issues, audits, and PRs are very welcome. Nothing in this repository claims a proof of the Riemann Hypothesis.

---

## Quick start

Install [Elan](https://lean-lang.org/install/) and Python 3, then run these commands from the repository root.

```sh
lake exe cache get
python3 scripts/verify_all.py newman
```

This compiles Newman and audits its four headline declarations. For the independent kernel and the complete build, see [Verification & Reproducibility](#verification--reproducibility).

---

## External Code Attribution

| Project | Upstream / Adapted Codebase | Scope of Reuse |
|---|---|---|
| `short-interval-primes` | **SALT** (`jyh/salt`) & **PNT+** (`PrimeNumberTheoremAnd`) | 462 of 481 public declarations adapt SALT's VK zero-free region and PNT+ helpers. |
| `ingham-zero-density` | **PNT+** (`PrimeNumberTheoremAnd`) | Uses selected explicit-formula / analytic helpers. |
| `pair-correlation-c1` | **Cheolmin Kim** (`cheolminkimresearch86/ep1-upper-bound`, `ep1-lower-bound`, Apache-2.0) | Reuses Kim's Lean 4 formalization of the degree-40 primal witness of **Chirre–Gonçalves–de Laat (2020)** (rigorous endpoint `1.3208` by **Carneiro–Milinovich–Ramos 2023**) and periodic-measure density framework (full Apache-2.0 `LICENSE`/`NOTICE` in [`notices/`](./lean/pair-correlation-c1/notices/)). |
| `grh-lean-improvements` | **`lsernau/grh-lean`** (Apache-2.0) | Independent replacements and constant strengthenings targeting upstream helper interfaces. |
| `ext1-bq-dedekind-zero-free` | **`AxiomMath/DedekindZetaZeroFree`** (`15f9d0d3`) | Applies `PATCH.diff` (128 files) retuning scale parameters to lower `31/32` to `1162199/1200000`. |

---

## Additional Unconditional Formalizations

| Project | Headline Declaration(s) | Summary | Lean Lines | Directory |
|---|---|---|---:|---|
| **Short-interval PNT ($\theta > 5/8$)** | `control_ingham_short_primes` | $\psi(x+x^\theta)-\psi(x) \sim x^\theta$ and $p_{n+1}-p_n \ll_\varepsilon p_n^{5/8+\varepsilon}$ *(built largely on SALT + PNT+)*. | 21,815 | [`lean/short-interval-primes/`](./lean/short-interval-primes/) |
| **Short-interval cubefree integers** | `Cubefree.cubefree_short_interval_iff`, `one_from_200`, `half_from_675` | Exact threshold for every $x \ge 2$ $C \ge (2^{1/7}\log 2)^{-1}$ (necessity at $x=2$); thresholds for large $x$ $\log x \ge 200, 675$ vs. Kumchev et al. Thm 4's unoptimized $2300, 75000$. | 7,020 | [`lean/cubefree-short-intervals/`](./lean/cubefree-short-intervals/) |
| **Analytic counterexamples** | `RMap.f2_zero`, `B2.continuous_beurling_counterexample`, `RLang.continuous_beurling_weil_witness` | Off-line zero ($\Re \rho>2$) of odd-FE series $f_{\kappa_-}$, continuous positive Beurling prime measure ($\rho=3/4$), and negative Weil witness $Q_{B2.F}(g)=-9/4096<0$. | 1,612 | [`lean/rmap-barriers/`](./lean/rmap-barriers/) |
| **`grh-lean` helper improvements** | `PositiveTypeBypass.card_mul_sum_det_eq_zero_le`, `FewTranslatesBypass.isSpread_tight_of_second_moment`, `FewTranslatesBypass.IsTightSpread.exists_few_two_stage_master` | Removes finite Fourier/`AddChar` dependencies and tightens greedy covering constants `5/2 → 3/2` (and `5/2 → 1` in Poincaré regime). | 458 | [`lean/grh-lean-improvements/`](./lean/grh-lean-improvements/) |
| **Dedekind $\zeta_K(s)$ zero-free region (`EXT-1-BQ`)** | `DedekindZetaZeroFree.main` | Unconditional $\zeta_K(s) \ne 0$ for $\Re s > 1162199/1200000$ ($s \ne 1$) over every number field $K$, lowering Cureton–Thorner's `31/32` Lean baseline by `301/1200000` (`nanoda_bin`: 210,363 decls, 0 errors; not claimed as literature best vs. Boyang Hu `hexagon:2610.00216v2` `7/8` [Lean unverified locally] and Liu `arXiv:2610.26835v2` `≈ 0.874887` [unformalized]). | Patch (128 files) | [`lean/ext1-bq-dedekind-zero-free/`](./lean/ext1-bq-dedekind-zero-free/) |
| **Quadratic twist zero-density (`Path A`)** | `QuadTwistFinal.card_bad_quadTwist_le` | Unconditional bound $\ll_{N,H,h,\eta} X^{1 - h/(3-2h) + \eta}$ for odd squarefree $1 < d \le X$ with a twist zero in $\Re s \ge \frac{1}{2}+h, |\Im s| \le H$, uniform in all $a \bmod N$ (`nanoda_bin`: 69,308 decls, 0 errors; standalone vs. `grh-lean` `1-h/18` & $d\equiv7\pmod8$, not literature best vs. Heath-Brown 1995 `1-4h/(3-2h)+ε`). | 2,269 | [`lean/quadratic-twist-density/`](./lean/quadratic-twist-density/) |
| **Nonvanishing twist prime & one-sided criterion** | `QuadTwistPrimeExist.exists_prime_quadTwist_ne_zero`, `OneSided.LFunction_ne_zero_of_primeRemainder_le` | `#52` unconditional existence of prime $d > 2$, $d \equiv a \pmod N$ with no twist zero in a box (`76,242` decls); `#56` **conditional reduction** (explicit hypothesis `hbound`: one-sided bound $R_q(d,x) \le x^{\beta-1}$ for all primes $d > 2$ in unit class $a$) $\Rightarrow L(\rho,\psi) \ne 0$ (`76,622` decls; removes `8 ∣ q`, `d ≡ 7 mod 8`). | 894 | [`lean/one-sided-criterion/`](./lean/one-sided-criterion/) |
| **Kronecker limit & Chowla–Selberg formula** | `KroneckerLimit.kronecker_first_limit`, `KroneckerClass.ImaginaryDiscriminant.kronecker_class_limit`, `ChowlaSelberg.chowla_selberg` | Unconditional Kronecker first limit formula, $\zeta_K = \zeta \cdot L(\cdot,\chi_\Delta)$, Dirichlet class-number formula, Lerch formula ($0 < a \le 1$), and Chowla–Selberg formula for all negative fundamental discriminants $\Delta = -D$ (`74,787` decls; $\tau_c$ existentially quantified via `RepresentsClasses`). | 2,648 | [`lean/chowla-selberg-kronecker/`](./lean/chowla-selberg-kronecker/) |
| **Ideal-zeta bounds & finite-genus mass model** | `SiegelMass.lintegral_le_idealZeta_mul`, `lintegral_gauss_sum_le_idealZeta`, `classSum_card_norm_one_eq_mass` | Abstract commutative-ring $\mathbb{R}_{\ge 0}^\infty$ covering bound; finite-field counting-measure Gauss-sum bound; orbit-stabilizer mass induction under explicit representative hypotheses `upper_unique`, `lower_unique`, `closed`, `exhaust` (`34,244` decls; finite/abstract model, not `grh-lean` adelic/profinite `Mass.lean`). | 583 | [`lean/siegel-mass-finite-model/`](./lean/siegel-mass-finite-model/) |
| **$p$-adic Haar Gauss-sum integral bound** | `PadicMass.lintegral_padic_gauss_le_idealZeta`, `PadicMass.lintegral_padic_gauss_le` | Unconditional bound $\int_{\mathbb{Q}_p} \lVert \int_{\mathbb{Z}_p^n} \psi(b\sum w_i^2)\,dw\rVert\,d\nu(b) \le (1 - p^{-\mu})^{-1}$ for odd prime $p$, $\mu > 0$, $n \ge 2(\mu+1)$ via conductor shells and `#57 lintegral_le_idealZeta_mul` (`38,383` decls; single-prime local model). | 512 | [`lean/padic-ideal-zeta-gauss/`](./lean/padic-ideal-zeta-gauss/) |
| **Rank-9 odd unimodular mass induction** | `GenusNine.genus_nine_mass_identity`, `GenusNine.upper_same_genus`, `standard_aut_card`, `mixed_aut_card` | Unconditional `18/#O(I_9) + 2/#O(E_8 ⊕ I_1) = 1/#O(I_8) + 1/#O(E_8)` via `#57 classSum_card_norm_one_eq_mass`, `CartanMatrix.E 8`, local congruence over all $\mathbb{Z}_p, \mathbb{R}$, and `#O(I_n) = 2^n n!` (`23,399` decls; excludes global 3rd-class nonexistence). | 507 | [`lean/genus-nine-mass/`](./lean/genus-nine-mass/) |

---

## Fourier Extremal Bounds & Quantitative Improvements

The Fourier extremal bounds below are unconditional. Their arithmetic applications take explicit literature inputs documented in [`INTERFACE_AUDIT.md`](./INTERFACE_AUDIT.md).

| Target | Literature Baseline | Certified Bound (Unconditional Part) | Conditional Arithmetic Bridge | Lines | Report |
|---|---|---|---|---:|---|
| **RH large prime-gap tail & 2nd moment** | Constant `163` (Erdős–Harcos–Kharel–Maga–Mezei–Toroczkai, *Math. Ann.* 388, 2024, Thm 1.8 — unoptimized) | $7.402109216 < M \le 7.44969616587$ | Under `RH` + `RHPrimeGapInput`: tail constant `< 24` for all $x\ge 2, N>0$; 2nd moment $\le 4.5395$ | 4,862 | [`REPORT.md`](./lean/rh-prime-gap-tail/REPORT.md) |
| **CMQR extremal constants ($k=1/2, 3, 1/3, 1/4$)** | CMQR (2024, `arXiv:2404.08380`, Thm 5) | $D(1/2) \in (0.6624, 0.664361)$, $D(3) \in (0.886431, 0.886591)$, $D(1/3) \in (0.605844, 0.609481)$, $D(1/4) \in (0.568770, 0.572409190)$ | Under `*ExplicitInput` (encoding CMQR Thm 3 & 6 `limsup ≤ D(k)`): GRH non-residue & AP least prime bounds | 4,126 | [`REPORT.md`](./lean/cmqr-extremal-series/REPORT.md) |
| **Simple-zeros pair correlation $C_1$** | Primal `< 1.3208` (CGL 2020 / CMR 2023, formalized by Kim) | $\frac{37187504835399}{28160000000000} \le C_1 < \frac{13208}{10000}$ (new global dual lower bound; $2 - C_1 < 0.679421$) | Under `RH → MontgomeryInput`: $m_1 \ge 2 - C_1 > 0.6792$ | 9,861 | [`REPORT.md`](./lean/pair-correlation-c1/REPORT.md) |
| **CMS prime-interval constant $1/\mathcal{C}^+(4)$** | Primal `0.851051124` (Malko 2026) | $0.85104 < 1/\mathcal{C}^+(4) < 0.8510511196544499$ (global optimum pinned within $1.112\times 10^{-5}$) | Under `RH` + `MalkoInput` + `FiniteData`: $\exists p \in (x, x + 0.85105112\sqrt{x}\log x]$ for $x \ge 4$ | 63,354 | [`REPORT.md`](./lean/fourier-extremal-cplus4/REPORT.md) |

### Hand Proof with Partial Lean Support
- **Pritsker (2005) Problem 1.4 / Baratchart et al. (2006) Question 8.1** ([`lean/pritsker-problem-1-4/REPORT.md`](./lean/pritsker-problem-1-4/REPORT.md)): Full resolution $\max_w B(w) = B(w_{\ast}) \in (0.9903591821, 0.9903591823)$ lives in the **hand proof** (`REPORT.md`). Weighted capacity $c_w$ is **not** defined in Lean (`V_w` is a free real parameter, `h_var` is a hypothesis, and `pritsker_jacobi_attainment` is definitional `rfl`); Lean verifies the algebraic reduction, unconditional existence of $u_{\ast}$, and the real harmonic maximum principle, paired with exact rational script `verify_numeric.py`.

---

## Work in Progress
- **Conrey–PRZZ Stage 1** ([`lean/conrey-przz-stage1/`](./lean/conrey-przz-stage1/), 331 lines): Signed shift fiber decomposition, arithmetic-progression Poisson summation, and AFE shift resummation (`Stage1`).

---

## Verification & Reproducibility

The [verifier](./scripts/verify_all.py) builds 18 registered targets in isolated directories and checks their named headline declarations for the standard Lean axioms. GitHub Actions runs seven Lean matrix jobs with up to three running concurrently. The root Lake library covers Newman. The Mathlib-only statement index is also compiled in CI.

```sh
# On macOS use: shasum -a 256 -c VERIFIED_CACHE.sha256
sha256sum -c VERIFIED_CACHE.sha256
lake exe cache get
sh scripts/verify_all.sh
```

Run `python3 scripts/verify_all.py mr2016` for MR2016 and its dependencies. Repeated runs reuse a build only when its source fingerprint, dependency fingerprints and pinned environment match. The source registry includes 1,337 Lean files, including `Statements.lean` and archived source copies.

### Independent kernel replay

Install Rust and fetch the Mathlib cache, then run these commands from the repository root.

```sh
cargo install --locked --git https://github.com/ammkrn/nanoda_lib \
  --rev 0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929 --bin nanoda_bin
sh scripts/verify_newman.sh
```

The command builds the pinned `lean4export` with the repository toolchain, exports the 90 Newman roots in `Audit.lean`, and runs `nanoda_bin` 0.4.32 with strict axiom enforcement. It retains the export, root list, settings, log and SHA-256 checksums in the printed `.lake/newman-kernel.*` directory. The classical-core CI job runs this replay and uploads its logs and checksums. Earlier reports preserve historical independent check counts. Historical receipts can refer to exports, logs and binaries kept outside this checkout, so a current replay comes with its own checksums.

---

## License

Original Lean 4 code and scripts are released under the **MIT License** ([`LICENSE`](./LICENSE)). Modules adapting upstream open-source Lean code (SALT, PNT+, Cheolmin Kim, `lsernau/grh-lean`) preserve their respective MIT / Apache-2.0 notices.

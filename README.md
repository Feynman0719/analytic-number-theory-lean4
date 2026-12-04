# Analytic Number Theory in Lean 4

[![Verify Lean 4 Proofs](https://github.com/Feynman0719/analytic-number-theory-lean4/actions/workflows/ci.yml/badge.svg)](https://github.com/Feynman0719/analytic-number-theory-lean4/actions/workflows/ci.yml)
[![License: MIT / Apache-2.0](https://img.shields.io/badge/License-MIT%20%2B%20Apache--2.0-yellow.svg)](#license)

[한국어 README](./README.ko.md) · [**`Statements.lean`** (Mathlib-only definitions & statements)](./Statements.lean) · [Conditional Interface Audit](./INTERFACE_AUDIT.md)

Lean 4 formalizations of four landmark theorems in analytic number theory — **Matomäki–Radziwiłł (2016) Theorem 1**, **Newman's conjecture ($\Lambda \ge 0$)**, **Levinson's $\kappa > 1/3$ theorem**, and **Ingham's zero-density theorem** — all **unconditional** (zero external literature hypotheses) and using only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

| Theorem | Main Lean Declaration | Statement Summary | Lean Lines | Directory |
|---|---|---|---:|---|
| **Matomäki–Radziwiłł (2016, *Annals*) Thm 1** | `MR2016.theorem_1` | $\exists C>1\ \forall f, X, h, \delta:\ \lvert\lbrace x \in [X,2X] : D(x) > \delta + 20000\frac{\log\log h}{\log h}\rbrace \rvert \le CX\bigl(\frac{(\log h)^{1/3}}{\delta^2 h^{\delta/25}} + \frac{1}{\delta^2(\log X)^{1/50}}\bigr)$ | 12,858 | [`lean/mr2016-theorem-1/`](./lean/mr2016-theorem-1/) |
| **Newman's conjecture $\Lambda \ge 0$** (Rodgers–Tao 2020 / Dobner 2020) | `Newman.realZeroTimes_nonnegative`, `Newman.infinitely_many_nonreal_zeros` | For every $t < 0$, $H(t, z)$ has infinitely many non-real zeros (ODE-free proof; no prior Lean formalization found in Mathlib/PNT+/SALT as of 2026-12) | 2,759 | [`lean/newman-conjecture/`](./lean/newman-conjecture/) |
| **Levinson's $\kappa > 1/3$** (Young 2010) | `Levinson.proportion_gt_one_third` | $\frac{1}{3} < \liminf_{T\to\infty} N_0(T)/N(T)$ (counted with multiplicity, via Young's shifted moments) | 11,001 | [`lean/levinson-one-third/`](./lean/levinson-one-third/) |
| **Ingham zero-density** | `control_ingham_density` | $N(\sigma, T) \ll T^{3(1-\sigma)/(2-\sigma)}(\log T)^5$ for $\frac{1}{2} \le \sigma \le 1, T \ge 2$ (includes shifted 4th moment of $\zeta(\frac{1}{2}+it)$) | 8,617 | [`lean/ingham-zero-density/`](./lean/ingham-zero-density/) |

> **Review & Provenance Notice**: Built with an **AI-assisted formalization workflow** (Lean 4.36.0 + Mathlib `fc4f59e5` + independent local cross-check via `lean4export` and `nanoda_bin v0.4.32`). Proofs are checked by the Lean kernel, but **theorem statements and literature interfaces have not yet been reviewed by a human expert** — issues, audits, and PRs are very welcome. Nothing in this repository claims a proof of the Riemann Hypothesis.

---

## External Code Attribution

| Project | Upstream / Adapted Codebase | Scope of Reuse |
|---|---|---|
| `short-interval-primes` | **SALT** (`jyh/salt`) & **PNT+** (`PrimeNumberTheoremAnd`) | 462 of 481 public declarations adapt SALT's VK zero-free region and PNT+ helpers. |
| `ingham-zero-density` | **PNT+** (`PrimeNumberTheoremAnd`) | Uses selected explicit-formula / analytic helpers. |
| `pair-correlation-c1` | **Cheolmin Kim** (`cheolminkimresearch86/ep1-upper-bound`, `ep1-lower-bound`, Apache-2.0) | Reuses Kim's Lean 4 formalization of the degree-40 primal witness of **Chirre–Gonçalves–de Laat (2020)** (rigorous endpoint `1.3208` by **Carneiro–Milinovich–Ramos 2023**) and periodic-measure density framework (full Apache-2.0 `LICENSE`/`NOTICE` in [`notices/`](./lean/pair-correlation-c1/notices/)). |
| `grh-lean-improvements` | **`lsernau/grh-lean`** (Apache-2.0) | Independent replacements and constant strengthenings targeting upstream helper interfaces. |

---

## Additional Unconditional Formalizations

| Project | Headline Declaration(s) | Summary | Lean Lines | Directory |
|---|---|---|---:|---|
| **Short-interval PNT ($\theta > 5/8$)** | `control_ingham_short_primes` | $\psi(x+x^\theta)-\psi(x) \sim x^\theta$ and $p_{n+1}-p_n \ll_\varepsilon p_n^{5/8+\varepsilon}$ *(built largely on SALT + PNT+)*. | 21,815 | [`lean/short-interval-primes/`](./lean/short-interval-primes/) |
| **Short-interval cubefree integers** | `Cubefree.cubefree_short_interval_iff`, `one_from_200`, `half_from_675` | All-$x \ge 2$ threshold $C \ge (2^{1/7}\log 2)^{-1}$ (necessity at $x=2$); large-$x$ thresholds $\log x \ge 200, 675$ vs. Kumchev et al. Thm 4's unoptimized $2300, 75000$. | 7,020 | [`lean/cubefree-short-intervals/`](./lean/cubefree-short-intervals/) |
| **Analytic counterexamples** | `RMap.f2_zero`, `B2.continuous_beurling_counterexample`, `RLang.continuous_beurling_weil_witness` | Off-line zero ($\operatorname{Re}\rho>2$) of odd-FE series $f_{\kappa_-}$, continuous positive Beurling prime measure ($\rho=3/4$), and negative Weil witness $Q_{B2.F}(g)=-9/4096<0$. | 1,612 | [`lean/rmap-barriers/`](./lean/rmap-barriers/) |
| **`grh-lean` helper improvements** | `PositiveType.card_mul_sum_det_eq_zero_le`, `New.isSpread_tight_of_second_moment`, `New.exists_few_two_stage_master` | Removes finite Fourier/`AddChar` dependencies and tightens greedy covering constants `5/2 → 3/2` (and `5/2 → 1` in Poincaré regime). | 458 | [`lean/grh-lean-improvements/`](./lean/grh-lean-improvements/) |

---

## Fourier Extremal Bounds & Quantitative Improvements

Each row below splits cleanly into an **unconditional** 1D Fourier extremal bound (zero external hypotheses) and a **conditional** arithmetic consequence taking an explicit literature hypothesis structure (audited 1:1 in [`INTERFACE_AUDIT.md`](./INTERFACE_AUDIT.md)):

| Target | Literature Baseline | Certified Bound (Unconditional Part) | Conditional Arithmetic Bridge | Lines | Report |
|---|---|---|---|---:|---|
| **RH large prime-gap tail & 2nd moment** | Constant `163` (Erdős–Harcos–Kharel–Maga–Mezei–Toroczkai, *Math. Ann.* 388, 2024, Thm 1.8 — unoptimized) | $7.402109216 < M \le 7.44969616587$ | Under `RH` + `RHPrimeGapInput`: tail constant `< 24` for all $x\ge 2, N>0$; 2nd moment $\le 4.5395$ | 4,862 | [`REPORT.md`](./lean/rh-prime-gap-tail/REPORT.md) |
| **CMQR extremal constants ($k=1/2, 3, 1/3, 1/4$)** | CMQR (2024, `arXiv:2404.08380`, Thm 5) | $D(1/2) \in (0.6624, 0.664361)$, $D(3) \in (0.886431, 0.886591)$, $D(1/3) \in (0.605844, 0.609481)$, $D(1/4) \in (0.568770, 0.572409)$ | Under `*ExplicitInput` (encoding CMQR Thm 3 & 6 `limsup ≤ D(k)`): GRH non-residue & AP least prime bounds | 4,126 | [`REPORT.md`](./lean/cmqr-extremal-series/REPORT.md) |
| **Simple-zeros pair correlation $C_1$** | Primal `< 1.3208` (CGL 2020 / CMR 2023, formalized by Kim) | $\frac{37187504835399}{28160000000000} \le C_1 < \frac{13208}{10000}$ (new global dual lower bound; $2 - C_1 < 0.679421$) | Under `RH → MontgomeryInput`: $m_1 \ge 2 - C_1 > 0.6792$ | 9,861 | [`REPORT.md`](./lean/pair-correlation-c1/REPORT.md) |
| **CMS prime-interval constant $1/\mathcal{C}^+(4)$** | Primal `0.851051124` (Malko 2026) | $0.85104 < 1/\mathcal{C}^+(4) < 0.8510511196544499$ (global optimum pinned within $1.11\times 10^{-5}$) | Under `RH` + `MalkoInput` + `FiniteData`: $\exists p \in (x, x + 0.85105112\sqrt{x}\log x]$ for $x \ge 4$ | 63,354 | [`REPORT.md`](./lean/fourier-extremal-cplus4/REPORT.md) |

### Hand Proof with Partial Lean Support
- **Pritsker (2005) Problem 1.4 / Baratchart et al. (2006) Question 8.1** ([`lean/pritsker-problem-1-4/REPORT.md`](./lean/pritsker-problem-1-4/REPORT.md)): Full resolution $\max_w B(w) = B(w_*) \in (0.9903591821, 0.9903591823)$ lives in the **hand proof** (`REPORT.md`). Weighted capacity $c_w$ is **not** defined in Lean (`V_w` is a free real parameter, `h_var` is a hypothesis, and `pritsker_jacobi_attainment` is definitional `rfl`); Lean verifies the algebraic reduction, unconditional existence of $u_*$, and the real harmonic maximum principle, paired with exact rational script `verify_numeric.py`.

---

## Work in Progress
- **Conrey–PRZZ Stage 1** ([`lean/conrey-przz-stage1/`](./lean/conrey-przz-stage1/), 331 lines): Signed shift fiber decomposition, arithmetic-progression Poisson summation, and AFE shift resummation (`Stage1`).

---

## Verification & Reproducibility

All 18 projects are registered in [`scripts/verify_all.py`](./scripts/verify_all.py) and built in 5 parallel GitHub Actions matrix jobs in [`.github/workflows/ci.yml`](./.github/workflows/ci.yml) (with `set -euo pipefail`, uploading full build + `#print axioms` logs as CI artifacts). Currently `lakefile.toml` exposes `Newman` as a Lake library, while all 18 projects are verified in isolated build directories by `scripts/verify_all.py`.

```bash
# 1. Verify SHA-256 checksums of all 1,335 Lean source files
sha256sum -c VERIFIED_CACHE.sha256   # macOS: shasum -a 256 -c VERIFIED_CACHE.sha256

# 2. Fetch pinned Mathlib cache (Lean 4.36.0)
lake exe cache get

# 3. Static soundness scan (0 sorry/axiom/native_decide/etc.)
sh scripts/static_scan.sh

# 4. Build & check #print axioms for selected project(s) (dependencies auto-resolved)
python3 scripts/verify_all.py newman mr2016
# Or verify all 18 projects:
sh scripts/verify_all.sh
```

---

## License

Original Lean 4 code and scripts are released under the **MIT License** ([`LICENSE`](./LICENSE)). Modules adapting upstream open-source Lean code (SALT, PNT+, Cheolmin Kim, `lsernau/grh-lean`) preserve their respective MIT / Apache-2.0 notices.

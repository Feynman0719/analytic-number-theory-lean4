# Kronecker First Limit, Class-Group Limit & Chowla–Selberg Formula (All Negative Fundamental Discriminants)

- **Headline Declarations**: `ChowlaSelberg.chowla_selberg`, `ChowlaSelberg.chowla_selberg_log` (with definitions `RepresentsClasses`, `gammaProduct`, `gammaSum`, `etaHeight`, `rootLevel`, `KroneckerClass.ImaginaryDiscriminant`), plus standalone components:
  - `#53`: `KroneckerLimit.kronecker_first_limit`, `lattice_normalization`, `summable_epstein`
  - `#54`: `KroneckerClass.ImaginaryDiscriminant.dedekind_factorization`, `kronecker_class_limit`, `field_discr`
  - `#55`: `ChowlaSelberg.lerch_formula`, `character_primitive`, `L_zero`, `deriv_L_zero`, `log_derivative_reflection`, `normalized_symmetry`
- **Toolchain**: Lean `4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Classification**: **Layer 1 unconditional** (zero external hypothesis structures or unformalized inputs; standard 3 axioms `{propext, Classical.choice, Quot.sound}`).

## Statement Summary
For every negative fundamental discriminant $\Delta = -D < 0$ (including $\Delta = -3, -4$ and even discriminants), let $K = \mathbb{Q}(\sqrt{\Delta})$ (`field_discr` fixes `discr K = Δ`), $h_K = \#\mathrm{Cl}_K$, $w_K = \#(\mathcal{O}_K^\times)$, and $\chi_\Delta$ be the primitive quadratic Kronecker character modulo $D$. Then there exists $\tau : \mathrm{Cl}_K \to \mathbb{H}$ such that each class $c \in \mathrm{Cl}_K$ satisfies `RepresentsClasses d τ` ($\sum_{I \in c} N(I)^{-s} = E(\tau_c, s) / (w_K (\sqrt{D}/2)^s)$ for $s > 1$) and
$$
\prod_{c \in \mathrm{Cl}_K} \sqrt{\Im\tau_c}\,|\eta(\tau_c)|^2
= (4\pi\sqrt{D})^{-h_K/2} \left(\prod_{x \bmod D} \Gamma\!\left(\frac{x}{D}\right)^{\chi_\Delta(x)}\right)^{w_K/4}.
$$

> **Scope & Calibration**:
> - Built independently in Lean 4.36.0 without importing `lsernau/grh-lean`.
> - In `chowla_selberg`, $\tau_c$ is existentially quantified via `RepresentsClasses` rather than explicitly given as reduced-form Heegner points (uniqueness of $E(\tau_c, s)$ and $\eta$-height follows mathematically from `HasSum` uniqueness + `#53`, not separately stated in Lean).
> - Classical formulas formalized for the first time in this environment (`진전 척도 ①`); not a quantitative improvement over classical results (`② 아니오`) and not an RH/qRH bottleneck resolution (`③ 아니오`).

## Modules (30 files)
- **Stage 1 (`#53 KroneckerLimit`, 3 files)**: `EpsteinZeta.lean`, `EpsteinRowError.lean`, `KroneckerLimit.lean`
- **Stage 2A (`#54 KroneckerClassFormula`, 17 files)**: `ClassLimit.lean`, `IdealFibers.lean`, `IdealGeometry.lean`, `ClassLattice.lean`, `PartialZeta.lean`, `Factorization.lean`, `ClassFormula.lean`, `NormProduct.lean`, `LocalIdeals.lean`, `Recurrence.lean`, `PrimeToGlobal.lean`, `LocalRoots.lean`, `PrimeCounts.lean`, `FundamentalPrime.lean`, `DiscriminantChar.lean`, `ImaginaryField.lean`, `KroneckerClassFormula.lean`
- **Stage 2B (`#55 ChowlaSelberg`, 10 files)**: `LerchBounds.lean`, `LerchFormula.lean`, `CharacterLerch.lean`, `EpsteinHeat.lean`, `HeatInversion.lean`, `EpsteinCompletion.lean`, `ClassSymmetry.lean`, `DiscriminantPrimitive.lean`, `ClassDerivative.lean`, `ChowlaSelberg.lean`

## Verification Receipt
- **Lean 4.36.0**: `-DautoImplicit=false -DwarningAsError=true`, 0 warnings/errors, static scan 0 forbidden keywords.
- **Independent Kernel (`nanoda_bin v0.4.32`, `num_threads=1`)**:
  - `lean4export` on `ChowlaSelberg` (10 headline/intermediate theorems): SHA-256 `1ebd778f0e838400ca55e61f1f628f739afa0e947100e8e2fba921a9ba8a833c`.
  - `nanoda_bin`: `Checked 74787 declarations with no errors` (stage counts: `58,853` / `73,993` / `74,787`).
- **Audit**: `제안=Gemini · 계산=GPT · 중간=Gemini · 최종=Claude` (Claude signature/hypothesis/receipt audit + 40-digit `mpmath` crosscheck on 10 discriminants $D \in \{3,4,7,8,11,15,20,23,24,84\}$, relative error $\le 1.4\times 10^{-40}$, `승격`, 2026-12-09).

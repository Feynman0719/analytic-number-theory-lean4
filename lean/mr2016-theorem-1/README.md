# Matomäki–Radziwiłł (2016, *Annals of Mathematics*) Theorem 1 in Lean 4

This directory contains an unconditional Lean 4.36.0 formalization of **Theorem 1** of K. Matomäki and M. Radziwiłł, *"Multiplicative functions in short intervals"*, *Annals of Mathematics* 183 (2016), 1015–1056.

## Main Theorem (`final/MR2016TheoremOne.lean`: `MR2016.theorem_1`)

**There exists an absolute constant $C > 1$** such that for every real-valued multiplicative function $f : \mathbb{N} \to \mathbb{R}$ satisfying $f(1) = 1$, $f(mn) = f(m)f(n)$ for coprime $m, n > 0$, and $|f(n)| \le 1$ for all $n > 0$, and for all real $X, h, \delta$ with $2 \le h \le X$ and $\delta > 0$:

Writing the closed-endpoint interval average discrepancy for integer $x \in [X, 2X]$ as

$$
D(x) = \left|\frac{1}{h}\sum_{x \le n \le x+h} f(n) - \frac{1}{X}\sum_{X \le n \le 2X} f(n)\right|
$$

(both sums include both endpoints via `Finset.Icc`, defined in `final/MR5Definitions.lean`), the number of exceptional starting points satisfies

$$
\left|\left\lbrace  x \in \mathbb{Z} \cap [X, 2X] : D(x) > \delta + 20000\,\frac{\log\log h}{\log h} \right\rbrace \right| \;\le\; C X \left(\frac{(\log h)^{1/3}}{\delta^2 h^{\delta/25}} + \frac{1}{\delta^2 (\log X)^{1/50}}\right).
$$

The single absolute constant $C > 1$ applies uniformly to all $f, X, h, \delta$.

## Directory Structure

- `stage1/` — Pretentious distance (`Distance.lean`) and Ramaré's identity / mean-value lemmas (`Ramare.lean`, `RamareMean.lean`).
- `stage2/` — Mellin/contour transforms, Gaussian and Gram minorants, and sharp block estimates (`Mellin.lean`, `MRContour.lean`, `MRMinorant.lean`, `SharpBlock.lean`, `SharpEstimate.lean`).
- `stage3/` — Halász-type decay, Euler-product shift/remainder bounds, Poisson/Mertens averaging, and Section 3 mean-energy estimates (`MR3Halasz.lean`, `MR3Euler*.lean`, `MR3SectionThree.lean`).
- `stage4/` — Large-value / small-value frequency decomposition, Ramaré polynomials, and Proposition assembly (`MR4LargeValues.lean`, `MR4SmallValues.lean`, `MR4RamarePoly.lean`, `MR4Proposition.lean`).
- `final/` — Core definitions (`MR5Definitions.lean`), long-interval and short-interval theorems (`MR5LongTheorem.lean`, `MR5ShortTheorem.lean`), and final assembly (`MR2016TheoremOne.lean` proving `MR2016.theorem_1`).

## Verification

- **Compiler**: Lean 4.36.0, `-DwarningAsError=true`, 0 `sorry`, 0 custom axioms, `#print axioms MR2016.theorem_1 ⊆ [propext, Classical.choice, Quot.sound]`.
- **Independent Kernel Check**: `lean4export` + `nanoda_bin v0.4.32` (**82,089 declarations, 0 errors**).
- **Reproduce**: From the repository root, run `python3 scripts/verify_all.py mr2016` (upstream dependencies `ingham` and `short-interval-primes` are resolved automatically; CI logs are uploaded as GitHub Actions artifacts).

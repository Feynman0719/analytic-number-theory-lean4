# Matomäki–Radziwiłł (2016, *Annals of Mathematics*) Theorem 1 in Lean 4

This directory contains an unconditional Lean 4.36.0 formalization of **Theorem 1** of K. Matomäki and M. Radziwiłł, *"Multiplicative functions in short intervals"*, *Annals of Mathematics* 183 (2016), 1015–1056.

## Main Theorem (`final/MR2016TheoremOne.lean`: `MR2016.theorem_1`)

For every real-valued 1-bounded multiplicative function $f$, all $2 \le h \le X$, and every $\delta > 0$, there exists an absolute constant $C > 1$ (with explicit inner constant $C' = 20000$) bounding the exceptional set where the short-interval average of $f$ on $[x, x+h]$ deviates from its long-interval average by more than $\delta$:
$$\frac{1}{X} \left|\left\{ x \in [X, 2X] : \left|\frac{1}{h}\sum_{x < n \le x+h} f(n) - \frac{1}{X}\sum_{X < n \le 2X} f(n)\right| > \delta \right\}\right| \;\le\; C \left(\frac{(\log h)^{1/3}}{\delta^2 h^{\delta/25}} + \frac{1}{\delta^2 (\log X)^{1/50}}\right).$$

## Directory Structure

- `stage1/` — Basic definitions, Dirichlet polynomials, and preliminary mean-value lemmas.
- `stage2/` — Decomposition into good/bad sets, Ramaré identity, and Parseval estimates.
- `stage3/` — Mean-square bounds on typical frequencies and Halász-type decay.
- `stage4/` — Large-value / zero-density inputs and short-range assembly.
- `final/` — Final assembly (`MR2016TheoremOne.lean` proving `MR2016.theorem_1`).

## Verification

- **Compiler**: Lean 4.36.0, `-DwarningAsError=true`, 0 `sorry`, 0 custom axioms, `#print axioms MR2016.theorem_1 ⊆ [propext, Classical.choice, Quot.sound]`.
- **Independent Kernel Check**: `lean4export` + `nanoda_bin v0.4.32` (**82,089 declarations, 0 errors**).
- **Reproduce**: From the repository root, run `python3 scripts/verify_all.py mr2016` (dependencies `ingham` and `short-interval-primes` are resolved automatically).

# Conrey–PRZZ Stage 1 (Work in Progress) in Lean 4

## Overview

This directory contains **Stage 1** (5 proof modules, 331 Lean lines) of a work-in-progress formalization of the Conrey–PRZZ shifted-divisor / off-diagonal framework toward $\kappa > 2/5$.

## Proved Declarations (`Stage1.lean`)

- `Conrey.sum_signed_fibers` (`ShiftedFiber.lean`): Signed shift fiber decomposition $\Delta = hm - kn$.
- `Conrey.gcd_reduced_congruence` & `Conrey.reduced_fiber_with_support` (`ReducedCongruence.lean`): $\gcd(h, k)$-reduced congruence and coordinate reconstruction.
- `Conrey.progression_poisson` (`ProgressionPoisson.lean`): Poisson summation formula on arithmetic progressions.
- `Conrey.branch_norm_summable` & `Conrey.branch_shift_hasSum` (`AfeShiftBlocks.lean`): Absolute summability and shift-by-shift resummation of the approximate functional equation branches.

## Verification & Reproduction

- **Compiler**: Lean 4.36.0, `-DautoImplicit=false -DwarningAsError=true`, 0 `sorry`, 0 custom axioms, `#print axioms ⊆ [propext, Classical.choice, Quot.sound]` (23 public declarations audited).
- **Independent Kernel Check**: `lean4export` + `nanoda_bin v0.4.32` (**57,502 declarations, 0 errors**).
- **Reproduce**: From the repository root, run `python3 scripts/verify_all.py conrey-przz-stage1` (dependencies are resolved automatically; CI logs are uploaded as GitHub Actions artifacts).

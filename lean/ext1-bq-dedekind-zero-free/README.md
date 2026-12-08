# EXT-1-BQ: Dedekind Zeta Zero-Free Half-Plane $\Re s > 1162199/1200000$

- **Headline Declaration**: `DedekindZetaZeroFree.main` (and `DedekindZetaZeroFree.dedekindZeta_ne_zero` in its dependency closure)
- **Upstream Baseline**: [`AxiomMath/DedekindZetaZeroFree`](https://github.com/AxiomMath/DedekindZetaZeroFree/tree/15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4) (`15f9d0d31f2336fbc38f8c111e8d3b46e337bfe4`, Cureton–Thorner `31/32`)
- **Toolchain**: Lean `4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Classification**: **Layer 1 unconditional** (zero external hypotheses; standard 3 axioms `{propext, Classical.choice, Quot.sound}`).

## What Was Improved
By retuning the 7 Poisson/contour scale parameters in `Scales.lean` to
`(a, b, S, L, g, u, v) = (269/400, 74733/200000, 1/5, 819/2500, 8801/10000, 3/25, 2/5)`
(`PATCH.diff`, 128 files), the unconditional zero-free half-plane for $\zeta_K(s)$ ($s \ne 1$) over every number field `K` improves from Cureton–Thorner's `31/32 = 0.96875` to **`1162199/1200000 ≈ 0.9684991667`** (a strict reduction of `301/1200000`).

> **Scope & Calibration**:
> - This improves the **Lean-certified `31/32` baseline**; it is **not** claimed as the unconditional literature best (Boyang Hu, `hexagon:2610.00216v2` / `Rogerhu12/hecke-seven-eighths`, claims `7/8` with Lean 4 formalization [not independently rebuilt/audited here], and Baiying Liu, `arXiv:2610.26835v2`, claims `Re s > ~0.874887` unformalized).
> - `DedekindZetaZeroFree.heckeCorollary` is **not** included in this release directory (not replayed through `nanoda_bin`; `RayClassCharacter` semantic audit pending).

## Verification Receipt
- **Lean 4.36.0**: `-DautoImplicit=false -DwarningAsError=true`, 0 warnings/errors, static scan 0 forbidden keywords.
- **Independent Kernel (`nanoda_bin v0.4.32`, `num_threads=1`)**:
  - `lean4export` on `DedekindZetaZeroFree.main`: `bq_main.ndjson` (`3,295,023,167 B`, SHA-256 `cacec09e7c2e67100fb9d5cc174fef3bfadb1f8aa0b30b894c0fad7a2d25ed62`).
  - `nanoda_bin kernel_main.json`: `Checked 210363 declarations with no errors` (`kernel_main.log`).
- **Audit**: `제안=Gemini · 계산=GPT · 중간=Gemini · 최종=Claude` (Claude signature/hypothesis/receipt audit `승격`, 2026-12-08).

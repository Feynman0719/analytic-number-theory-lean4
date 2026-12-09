# Quadratic Twist Zero-Density Estimate (Path A, Odd Squarefree $d$)

- **Headline Declaration**: `QuadTwistFinal.card_bad_quadTwist_le` (with supporting definitions `HasTwistZero`, `badDiscriminants`, `QuadTwistFinal.quadTwist` and 12 modular components across `VERIFIED #47–#51`)
- **Toolchain**: Lean `4.36.0` (`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`), Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Classification**: **Layer 1 unconditional** (zero external hypothesis structures or unformalized inputs; standard 3 axioms `{propext, Classical.choice, Quot.sound}`).

## Statement Summary
For any fixed $N \ge 1$, $H \ge 0$, $0 < h < 1/2$, and $\eta > 0$, there exists $C \ge 0$ such that for all sufficiently large $X \in \mathbb{N}$ and all residue classes $a \in \mathbb{Z}/N\mathbb{Z}$ (uniformly, including $a = 0$ and non-units),
$$
\#\bigl\{1 < d \le X : d\text{ odd, squarefree},\ d \equiv a \!\!\pmod N,\ \exists \xi \!\!\pmod N,\ \rho \in \mathbb{C}\text{ with }\Re\rho \ge \tfrac12 + h,\ |\Im\rho| \le H,\ L(\rho, \xi \cdot (\cdot \mid d)) = 0\bigr\}
\le C \, X^{1 - \frac{h}{3 - 2h} + \eta},
$$
where $(\cdot \mid d)$ is `jacobiSym`, $L$ is Mathlib's `DirichletCharacter.LFunction` at level $N d$ (allowing non-primitive characters), and $\xi$ ranges over all complex Dirichlet characters modulo $N$ (including the principal character).

> **Scope & Calibration**:
> - Built independently in Lean 4.36.0 without importing `lsernau/grh-lean`.
> - Compared to the `grh-lean` baseline `zero_density_quadTwist` (prime $d \equiv 7 \pmod 8$ in coprime classes, exponent $1 - h/18$), this removes the $d \equiv 7 \pmod 8$ and unit-class restrictions and improves the exponent to $1 - h/(3 - 2h) + \eta$ (via $L^2$ tail integration, Hadamard three-lines interpolation including $w = 1$, and Pólya–Vinogradov for odd non-square Jacobi sums). Note that the proof discards the congruence condition $d \equiv a \pmod N$, so it bounds all odd squarefree $d \le X$ without a $1/\varphi(N)$ saving per class, and $C$ depends on $N, H, h, \eta$ without an explicit polynomial dependence on $H$.
> - **Not literature best**: Heath-Brown (1995, *Acta Arith.* 72, Thm 3) gives $X^{1 - 4h/(3 - 2h) + \varepsilon}$ (with polynomial $H$ dependence) for primitive real characters, so the saving $h/(3 - 2h)$ here is $1/4$ of Heath-Brown's exponent (direct extension to complex $\xi$ twists is not checked here). Not an RH/qRH bottleneck resolution.

## Modules (13 files)
1. **Tail $L^2$ Bound (`#47`)**: `QuadTwistL2Tail.lean`
2. **Three-Lines Interpolation (`#48`)**: `QuadTwistThreeLines.lean`
3. **Jacobi Pólya–Vinogradov & Theta Mean (`#49`)**: `QuadTwistPV.lean`, `QuadTwistThetaMean.lean`, `QuadTwistBridge.lean`
4. **Mellin / Theta Functional Equation / Zero Detector (`#50`)**: `ThetaEnvelope.lean`, `CutMellin.lean`, `ThetaReciprocity.lean`, `FoldedTheta.lean`, `QuadTwistZeroDetect.lean`
5. **Conductor Reduction & Final Assembly (`#51`)**: `QuadTwistConductor.lean`, `QuadTwistCells.lean`, `QuadTwistFinal.lean`

## Verification Receipt
- **Lean 4.36.0**: `-DautoImplicit=false -DwarningAsError=true`, 0 warnings/errors, static scan 0 forbidden keywords.
- **Independent Kernel (`nanoda_bin v0.4.32`, `num_threads=1`)**:
  - `lean4export` on `QuadTwistFinal` (7 headline theorems): SHA-256 `65f76e86bf8a8bdc76b1c82764fbdc905c91e7e06eb674479d81572d6d6e95a0`.
  - `nanoda_bin`: `Checked 69308 declarations with no errors` (stage counts: 42,558 / 47,575 / 46,783 / 60,873 / 69,308).
- **Audit**: `제안=Gemini · 계산=GPT · 중간=Gemini · 최종=Claude` (Claude signature/hypothesis/receipt audit `승격`, 2026-12-09).

# Pritsker (2005) Problem 1.4 / Baratchart et al. (2006) Question 8.1

> **Status**: Hand proof complete · Partial Lean 4 + `nanoda_bin` formalization (analytic inputs explicit) · Publication priority unconfirmed (Chudnovsky 1984 / Nair 1982 / MathSciNet–zbMATH full-text check pending)

## Summary

For integer polynomial-type weights on $[0,1]$ of the form

```math
w(x) = \prod_{i=1}^{k} |Q_i(x)|^{a_i}, \qquad 0 \ne Q_i \in \mathbb{Z}[x],\quad \deg Q_i \le m_i,\quad a_i > 0,
```

with weighted degree $\alpha = \sum_{i=1}^k a_i m_i$ and weighted capacity $c_w = \exp(-V_w)$, Pritsker (*Canad. J. Math.* 57 (5) (2005), 1080–1101, `arXiv:1307.5361`, Problem 1.4; restated by Pritsker as Question 8.1 in Baratchart et al., *ETNA* 25 (2006), 511–525) asked for the supremum

```math
B := \sup_w B(w), \qquad B(w) := \frac{-2 \log c_w}{4\alpha + 3} = \frac{2 V_w}{4\alpha + 3},
```

and, if $B < 1$, whether $B$ is attained.

**Main Result (Hand Proof + Certified Rational Interval Arithmetic + Lean 4 / `nanoda_bin` Reduction):**

```math
B = \max_w B(w) = B(w_{\ast}), \qquad 0.9903591821 < B < 0.9903591823.
```

The supremum is attained by the symmetric Jacobi weight

```math
w_{\ast}(x) = [x(1-x)]^{u_{\ast}/2}, \qquad 0.391911620 < u_{\ast} < 0.391911621.
```

Its exponent $u_{\ast}$ is unique within the symmetric Jacobi family; global uniqueness across all weights of form (1.12) is not claimed.

**Immediate Corollary (Direct Potential-Theoretic Proof of Pritsker eq. (1.14)):**
Pritsker's Proposition 1.3 deduced $B(w) < 1$ for each fixed $w$ from Littlewood's $\Omega_\pm(x^{3/2})$ oscillation theorem and asked for a direct potential-theoretic argument explaining (1.14). The uniform upper bound $B(w) \le B(w_{\ast}) < 1$ provides a direct potential-theoretic proof independent of Littlewood's oscillation theorem.

---

## Proof Outline (Hand Proof)

1. **Test-Measure Variational Upper Bound.**
   Fix a symmetric Jacobi weight $w_u(x) = [x(1-x)]^{u/2}$ ($u > 0$) with equilibrium measure $\mu_u$, support $S = [\ell, 1-\ell] \subset (0,1)$, logarithmic potential $U(z) = \int \log(1/|z-t|)\,d\mu_u(t)$, equilibrium energy $I(\mu_u)$, and modified Robin constant $F_u$ satisfying the Frostman identity $U(x) = F_u + \frac{u}{2}\log(x(1-x))$ on $S$. By the variational characterization of weighted equilibrium energy (Saff–Totik), for any weight $w = \prod_i |Q_i|^{a_i}$,

```math
V_w \le I(\mu_u) + 2 \sum_{i=1}^k a_i \left(-\int_S \log |Q_i(t)|\,d\mu_u(t)\right).
```

2. **Real Harmonic Maximum Principle.**
   Define $H(z) := U(z) + \frac{1}{2}\log|z(1-z)|$ on $\mathbb{C} \setminus \lbrace 0,1\rbrace$ and $L_u := F_u - (1+u)\log 2$.
   - Since $\mu_u$ has bounded continuous density on $S$, $U$ is continuous on $\mathbb{C}$, so $H$ is continuous on $\mathbb{C} \setminus \lbrace 0,1\rbrace$.
   - On $S$, $x(1-x) \le 1/4$ and the Frostman identity imply $H(x) = F_u + \frac{1+u}{2}\log(x(1-x)) \le L_u$, with equality at $x = 1/2$.
   - On $\mathbb{C} \setminus (S \cup \lbrace 0,1\rbrace)$, $H$ is harmonic (locally the real part of a holomorphic function on any disk avoiding $S \cup \lbrace 0,1\rbrace$); $H(z) \to -\infty$ as $z \to 0, 1$; and $H(z) \to 0$ as $|z| \to \infty$.
   - By the real harmonic maximum principle, $H(z) \le \max(0, L_u)$ for all $z \in \mathbb{C} \setminus \lbrace 0,1\rbrace$.

3. **All-Degree Integer Polynomial Bound.**
   Write any nonzero $Q \in \mathbb{Z}[x]$ as $Q(x) = x^h (1-x)^j R(x)$ with $R \in \mathbb{Z}[x]$ and $R(0)R(1) \ne 0$. Factoring $R(z) = A \prod_{r=1}^d (z - \zeta_r)$ over $\mathbb{C}$ (counted with multiplicity) gives

```math
|A|^2 \prod_{r=1}^d |\zeta_r(1-\zeta_r)| = |R(0)R(1)| \ge 1.
```

   Summing $H(\zeta_r) \le \max(0, L_u)$ over all roots $\zeta_r$ (real or complex, inside or outside $S$) yields

```math
-\int_S \log|R(t)|\,d\mu_u(t) = -\log|A| + \sum_{r=1}^d U(\zeta_r) \le d \max(0, L_u) - \tfrac{1}{2}\log|R(0)R(1)| \le d \max(0, L_u).
```

   The endpoint factors contribute $(h+j)\,e_u$, where $e_u := U(0) = U(1)$. Hence whenever $\max(0, L_u) \le e_u$ and $m \ge \deg Q$, since $e_u \ge 0$,

```math
-\int_S \log|Q(t)|\,d\mu_u(t) \le (\deg Q)\,e_u \le m\,e_u.
```

4. **Optimal Exponent $u_{\ast}$ and Equality Attainment.**
   Using the Jacobi equilibrium density (Pritsker 2005, §2) and Selberg integral evaluation (derived here) for symmetric Jacobi weights $w_u$:
   - $V(u) = J(2u+1) - 2 J(u) - J(0)$ where $J(t) = F_{\mathrm{ant}}(t+1) - F_{\mathrm{ant}}(t)$ and $F_{\mathrm{ant}}(s) = \frac{1}{2} s^2 \log s - \frac{1}{4} s^2$ ($F_{\mathrm{ant}}(0)=0$), which satisfies $V''(u) < 0$ on $(0,\infty)$,
   - $e_u = \frac{1}{2} V'(u)$, $I(\mu_u) = V(u) - u V'(u)$, $F_u = V(u) - \frac{u}{2} V'(u)$, and $B_{\mathrm{jac}}(u) = \frac{2 V(u)}{4u+3}$.
   The stationarity equation $g_{\mathrm{opt}}(u) := (4u+3) V'(u) - 4 V(u) = 0$ has a unique solution $u_{\ast} \in (3/8, 2/5)$ (numerically $u_{\ast} \approx 0.39191162052$), at which $e_{u_{\ast}} = \frac{2}{3} I(\mu_{u_{\ast}}) = B_{\mathrm{jac}}(u_{\ast}) > L_{u_{\ast}} > 0$. Substituting into Step 1 yields

```math
2 V_w \le 2 I(\mu_{u_{\ast}}) + 4 \alpha e_{u_{\ast}} = (4\alpha + 3) B_{\mathrm{jac}}(u_{\ast}), \qquad \text{i.e. } B(w) \le B_{\mathrm{jac}}(u_{\ast}).
```

   Equality is attained by $w_{\ast}(x) = |x|^{u_{\ast}/2} |1-x|^{u_{\ast}/2}$ ($Q_1 = x$, $Q_2 = x-1$, $m_1 = m_2 = 1$, $a_1 = a_2 = u_{\ast}/2$, $\alpha = u_{\ast}$).

---

## Exact Boundary of Lean 4 + `nanoda_bin` Certification

| Component | Status | Exact Declaration / Notes |
|---|---|---|
| Properties of closed-form $V(u), V'(u), V''(u) < 0$ | **Lean 4 + `nanoda_bin` (unconditional)** | `PritskerProblem14.lean`, `PritskerProblem14Full.lean` |
| Explicit rational witness at $u = 2/5$: $0 \le L(2/5) \le e(2/5) < 993/1000$ and $\frac{2}{3} I(2/5) < 993/1000$ | **Lean 4 + `nanoda_bin` (unconditional)** | `rational_witness_two_fifths` |
| Application of the $u = 2/5$ witness to $2 V_w / (4\alpha + 3) < 993/1000$ | **Conditional Lean theorem** | `pritsker_sup_lt_one_rational_witness` (given `h_max`, `hU0`, `hU1`, `h_var`) |
| Unconditional existence of $u_{\ast} \in [3/8, 2/5]$ with $g_{\mathrm{opt}}(u_{\ast})=0$, $L_{\mathrm{jac}}(u_{\ast}) \le B_{\mathrm{jac}}(u_{\ast}) < 993/1000$ | **Lean 4 + `nanoda_bin` (unconditional)** | `exists_optimal_u_star` |
| Real harmonic maximum principle ($H \le \max(0, L)$ on $\mathbb{C}\setminus\lbrace 0,1\rbrace$) | **Lean 4 + `nanoda_bin` (unconditional, non-vacuous)** | `h_max_of_harmonic_max_principle` |
| All-degree integer polynomial bound via $\lVert R(0)R(1)\rVert \ge 1$ & endpoint factoring | **Lean 4 + `nanoda_bin` (algebraic reduction)** | `int_poly_potential_bound_of_ne_zero`, `int_poly_potential_bound_all` (given the potential upper bound and endpoint values) |
| Combined global bound $2 V_w / (4\alpha + 3) \le B_{\mathrm{jac}}(u_{\ast})$ | **Conditional Lean theorem** | `pritsker_problem_1_4_upgraded` (conditional on `h_var`, `hH_cont`, `hH_harm`, `hH_on_S`, `hH_zero`, `hH_one`, `hH_infty`, `U 0 = U 1 = e_jac u_{\ast}`) |
| Degree identity and definitional equality for the explicit Jacobi formula at $Q = [X, X-1], a = u_{\ast}/2$ | **Lean 4 + `nanoda_bin` (definitional)** | `pritsker_jacobi_attainment` |
| Saff–Totik equilibrium variational inequality `h_var` | **Hand proof (explicit hypothesis)** | Standard weighted potential theory (Saff–Totik, Ch. I) |
| Frostman identity on $S$: $U(x) = F_{\mathrm{jac}}(u_{\ast}) + \frac{u_{\ast}}{2}\log(x(1-x))$ (giving `hH_on_S`) | **Hand proof (explicit hypothesis)** | Standard Jacobi equilibrium measure (Saff–Totik, Ch. IV; Pritsker §2) |
| Endpoint values $U(0) = U(1) = e_{\mathrm{jac}}(u_{\ast})$ | **Hand proof (explicit hypothesis)** | Standard Jacobi equilibrium potential |
| Continuity on $\mathbb{C}\setminus\lbrace 0,1\rbrace$, local harmonicity on $S^c\setminus\lbrace 0,1\rbrace$, and limits at $0, 1, \infty$ | **Hand proof (explicit hypotheses)** | Standard Jacobi equilibrium potential |
| Potential-to-algebraic bridge `polyScore U Q = -∫ log|Q| dμ` | **Hand proof** | `polyScore` is defined algebraically over complex roots in Lean |
| Degree upper-bound step $m_i \ge \deg Q_i \implies \sum a_i \deg Q_i \le \alpha$ | **Hand proof (1 line)** | Follows from $a_i \ge 0$ (and $e_{\mathrm{jac}}(u_{\ast}) > 0$ preserves the upper bound) |
| Identification of closed-form $V(u_{\ast})$ with $-\log c_{w_{\ast}}$ | **Hand proof** | Jacobi equilibrium density (Pritsker 2005, §2) + Selberg integral evaluation (derived here) |
| 10-digit bounds $u_{\ast} \in (0.391911620, 0.391911621)$, $B \in (0.9903591821, 0.9903591823)$, $L(u_{\ast}) \in [0.908872429822, 0.908872430007]$ | **Exact rational interval arithmetic** | `verify_numeric.py` (exact `Fraction` arithmetic, outward-rounded printing; separate non-rigorous `mpmath` quadrature cross-check gives $U(0) \approx 0.990359182$, $\frac{2}{3}I \approx 0.990359182$) |

---

## Verification Receipts (Lean 4.36.0 + `nanoda_bin v0.4.32`)

- **Toolchain**: `leanprover/lean4:v4.36.0`, Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
- **Flags**: `-DautoImplicit=false -DwarningAsError=true` (0 errors, 0 warnings)
- **Static Scan**: 0 occurrences of `axiom`, `sorry`, `admit`, `opaque`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `extern`, `trustCompiler`
- **Axioms (`#print axioms`)**: All 9 public theorems depend solely on `[propext, Classical.choice, Quot.sound]`. *(Axiom soundness is established both by Lean's `#print axioms` output and by `nanoda_bin` exiting with status 0 under `unpermitted_axiom_hard_error: true`, independent of the `"Unable to print axioms"` pretty-printer diagnostic.)*
- **Files & `nanoda_bin` (strict mode, `unpermitted_axiom_hard_error: true`)**:
  - `PritskerProblem14.lean`:
    - Source SHA-256: `b4ecc85c3830845068eed7ad788174c3ceec5f38b46eaa07dc20ee6f990f3035`
    - `proofs.ndjson` SHA-256: `066f686054dc279c75a7fc6b974e46b9ecafca75809a3caed4240cc3d19ca957`
    - `nanoda_bin`: **51,156 declarations, 0 typechecker errors; 1 pretty-printer diagnostic (`"Unable to print axioms"`)**
  - `PritskerProblem14Full.lean`:
    - Source SHA-256: `b95a93925e4c3c8c049b74293a34eba43cedd3505f5e4faa8615925319ec508e`
    - `proofs_full.ndjson` SHA-256: `d429176da493c0d8c301458cfaff5f8207fdecd69f1063fd56ca7f1ecafa2328`
    - `nanoda_bin`: **57,630 declarations, 0 typechecker errors; 1 pretty-printer diagnostic (`"Unable to print axioms"`)**
  - `verify_numeric.py`:
    - Source SHA-256: `d9bab36c8b72fe50bf8decca7fc7454fe1d7a022c6f8bf713cff3519d3689579`

---

## Literature & Precedent Note

- **Methodological context**: Fixed test-measure / auxiliary-function duality paired with integer resultant or norm lower bounds is a classical paradigm in integer transfinite diameter and trace problems; we claim no novelty for the general duality method itself, only its application to Pritsker (2005) Problem 1.4 / Baratchart et al. (2006) Question 8.1.
- **Publication status**: Not found in Pritsker (*Canad. J. Math.* 2005, `arXiv:1307.5361`), Pritsker (*ETNA* 2006, pp. 259–277), Baratchart et al. (*ETNA* 2006, pp. 511–525, §8 Question 8.1), Borwein–Pritsker (2009, `arXiv:1307.5456`), Pritsker's survey (`arXiv:1307.6200`), Bazzanella–Sanna (`arXiv:2604.15157`), or title-level inspection of 13 Semantic Scholar citing papers. Full-text verification of Chudnovsky (1984), Nair (1982), and MathSciNet/zbMATH citation indexes has not yet been completed, so publication priority is not asserted.

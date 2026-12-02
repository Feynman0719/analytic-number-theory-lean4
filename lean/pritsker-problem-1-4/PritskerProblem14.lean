import Mathlib

/-!
# Algebraic Reduction and Closed-Form Bounds for Pritsker (2005) Problem 1.4

This module formalizes the algebraic integer-polynomial reduction, closed-form Selberg/Jacobi
energy formulas, explicit rational witness (`u = 2/5`), and conditional global upper bound for
Pritsker's Problem 1.4 (I. E. Pritsker, *The Gelfond–Schnirelman Method in Prime Number Theory*,
*Canad. J. Math.* 57 (5) (2005), 1080–1101; `arXiv:1307.5361`; restated by Pritsker as
Question 8.1 in Baratchart et al., *ETNA* 25 (2006), 511–525).

The equilibrium variational inequality (`h_var`) and potential bounds (`h_max`, `hU0`, `hU1`) are
passed as explicit hypotheses here; the identification of the closed-form energy `V(u)` with
`-log c_{w_u}` and of `polyScore U Q` with `-∫ log |Q| dμ` remains in the hand proof. See
`PritskerProblem14Full.lean` for the unconditional existence of `u_*` and the real harmonic
maximum-principle derivation of `h_max`, and `REPORT.md` for the exact boundary between
machine-checked and hand-proved components.

## Structure of the formalization
1. **Section 1 (Algebraic Potential Core)**:
   For any `U : ℂ → ℝ` satisfying `U(z) + (1/2) log ‖z(1-z)‖ ≤ L` for `z ≠ 0, 1` and
   `U(0) = U(1) = e` with `L ≤ e`:
   - `int_poly_potential_bound_of_ne_zero`: for every nonzero `Q ∈ ℤ[X]` with `Q(0) ≠ 0` and
     `Q(1) ≠ 0`, `-log ‖leadingCoeff Q‖ + ∑_{r ∈ roots Q_ℂ} U(r) ≤ (natDegree Q) * L`,
     using `|Q(0) * Q(1)| ≥ 1`.
   - `int_poly_potential_bound_all`: factoring out endpoint roots `X^h (X-1)^j`, every nonzero
     `Q ∈ ℤ[X]` satisfies `-log ‖leadingCoeff Q‖ + ∑_{r ∈ roots Q_ℂ} U(r) ≤ (natDegree Q) * e`.
2. **Section 2 (Closed-Form Selberg/Jacobi Energy & Exact Derivatives)**:
   Exact definition of `J(t) = F_ant(t+1) - F_ant(t)`, `V(u) = J(2u+1) - 2 J(u) - J(0)`,
   `V'(u)`, `e(u) = V'(u)/2`, `I(u) = V(u) - u V'(u)`, `L(u) = V(u) - (u/2) V'(u) - (1+u) log 2`,
   and `B_jac(u) = 2 V(u) / (4u + 3)`, with `HasDerivAt` proofs.
3. **Section 3 (Kernel-Certified Rational Bounds)**:
   Elementary Taylor bounds on `log ((1+x)/(1-x))` certify `log 2, log 3, log 5, log 7` and prove
   the explicit rational witness at `u = 2/5`: `0 ≤ L(2/5) ≤ e(2/5) < 993/1000` and
   `(2/3) * I(2/5) < 993/1000 < 1`.
4. **Section 4 (Conditional Global Bounds)**:
   - `pritsker_sup_lt_one_rational_witness`: conditional bound `2 V_w / (4α + 3) < 993/1000 < 1`
     using the explicit rational witness at `u = 2/5`.
   - `pritsker_problem_1_4_global_max`: conditional bound `2 V_w / (4α + 3) ≤ B_jac(u_*)` given
     a stationary point `u_*`, `h_max`, and `h_var`.
-/

open Polynomial Finset BigOperators Real

namespace PritskerProblem14

/-! ### Section 1: Exact Algebraic Potential Bound for All `Q ∈ ℤ[X]` -/

section AlgebraicCore

/-- The logarithmic energy score of a nonzero integer polynomial `Q` against a potential `U`:
`-log ‖leadingCoeff Q‖ + ∑_{r ∈ roots Q_ℂ} U(r)`. -/
noncomputable def polyScore (U : ℂ → ℝ) (Q : ℤ[X]) : ℝ :=
  -Real.log ‖(Q.leadingCoeff : ℂ)‖ + ((Q.map (Int.castRingHom ℂ)).roots.map U).sum

/-- For any nonzero `Q ∈ ℤ[X]`, `Q.map (Int.castRingHom ℂ)` is nonzero and preserves `natDegree`
and `leadingCoeff`. -/
lemma map_int_ne_zero {Q : ℤ[X]} (hQ : Q ≠ 0) : Q.map (Int.castRingHom ℂ) ≠ 0 := by
  intro h
  apply hQ
  ext n
  have := congr_arg (fun p ↦ p.coeff n) h
  simpa using this

lemma map_int_natDegree (Q : ℤ[X]) : (Q.map (Int.castRingHom ℂ)).natDegree = Q.natDegree :=
  Polynomial.natDegree_map_eq_of_injective Int.cast_injective Q

lemma map_int_leadingCoeff (Q : ℤ[X]) :
    (Q.map (Int.castRingHom ℂ)).leadingCoeff = (Q.leadingCoeff : ℂ) :=
  Polynomial.leadingCoeff_map_of_injective Int.cast_injective Q

lemma card_roots_map_int {Q : ℤ[X]} :
    (Q.map (Int.castRingHom ℂ)).roots.card = Q.natDegree := by
  rw [← map_int_natDegree Q]
  exact IsAlgClosed.splits (Q.map (Int.castRingHom ℂ)) |>.natDegree_eq_card_roots.symm

/-- Key arithmetic identity: for `Q ∈ ℤ[X]` with `Q(0) ≠ 0` and `Q(1) ≠ 0`,
`1 ≤ ‖A‖ ^ 2 * ∏_{r ∈ roots Q_ℂ} ‖r * (1 - r)‖`. -/
lemma one_le_leadingCoeff_sq_mul_prod_roots {Q : ℤ[X]} (hQ0 : Q.eval 0 ≠ 0) (hQ1 : Q.eval 1 ≠ 0) :
    (1 : ℝ) ≤ ‖(Q.leadingCoeff : ℂ)‖ ^ 2 *
      ((Q.map (Int.castRingHom ℂ)).roots.map fun r : ℂ ↦ ‖r * (1 - r)‖).prod := by
  set Qc : ℂ[X] := Q.map (Int.castRingHom ℂ)
  have hQ_ne : Q ≠ 0 := fun h ↦ hQ0 (by simp [h])
  have hsplit : Qc = C Qc.leadingCoeff * (Qc.roots.map fun r ↦ X - C r).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      ((IsAlgClosed.splits Qc).natDegree_eq_card_roots.symm)).symm
  have heval0 : Qc.eval 0 = Qc.leadingCoeff * (Qc.roots.map fun r ↦ -r).prod := by
    conv_lhs => rw [hsplit]
    simp [Polynomial.eval_multiset_prod]
  have heval1 : Qc.eval 1 = Qc.leadingCoeff * (Qc.roots.map fun r ↦ 1 - r).prod := by
    conv_lhs => rw [hsplit]
    simp [Polynomial.eval_multiset_prod]
  have hprod_eval : Qc.eval 0 * Qc.eval 1 =
      Qc.leadingCoeff ^ 2 * (Qc.roots.map fun r ↦ (-r) * (1 - r)).prod := by
    rw [heval0, heval1]
    have hmul : (Qc.roots.map fun r ↦ -r).prod * (Qc.roots.map fun r ↦ 1 - r).prod =
        (Qc.roots.map fun r ↦ (-r) * (1 - r)).prod := by
      induction Qc.roots using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        rw [← ih]
        ring
    rw [← hmul]
    ring
  have hnorm_prod : ‖Qc.eval 0 * Qc.eval 1‖ =
      ‖(Q.leadingCoeff : ℂ)‖ ^ 2 * (Qc.roots.map fun r ↦ ‖r * (1 - r)‖).prod := by
    have h_mprod : ∀ s : Multiset ℂ, ‖(s.map fun r ↦ (-r) * (1 - r)).prod‖ =
        (s.map fun r ↦ ‖r * (1 - r)‖).prod := by
      intro s
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
          norm_mul, ih, neg_mul, norm_neg]
    rw [hprod_eval, map_int_leadingCoeff, norm_mul, norm_pow, h_mprod]
  have h_int_eval : Qc.eval 0 * Qc.eval 1 = ((Q.eval 0 * Q.eval 1 : ℤ) : ℂ) := by
    simp [Qc]
  have h_int_ne : Q.eval 0 * Q.eval 1 ≠ 0 := mul_ne_zero hQ0 hQ1
  have h_one_le : (1 : ℝ) ≤ ‖((Q.eval 0 * Q.eval 1 : ℤ) : ℂ)‖ := by
    rw [Complex.norm_intCast]
    have hpos : (1 : ℤ) ≤ |Q.eval 0 * Q.eval 1| := Int.one_le_abs h_int_ne
    exact_mod_cast hpos
  rw [← hnorm_prod, h_int_eval]
  exact h_one_le

/-- **Core Algebraic Bound (endpoint-free case).**
If `U(z) + (1/2) log ‖z(1-z)‖ ≤ L` for all `z ≠ 0, 1`, then for every `Q ∈ ℤ[X]` with
`Q(0) ≠ 0` and `Q(1) ≠ 0`, `polyScore U Q ≤ Q.natDegree * L`. -/
theorem int_poly_potential_bound_of_ne_zero {U : ℂ → ℝ} {L : ℝ}
    (h_max : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖ ≤ L)
    {Q : ℤ[X]} (hQ0 : Q.eval 0 ≠ 0) (hQ1 : Q.eval 1 ≠ 0) :
    polyScore U Q ≤ (Q.natDegree : ℝ) * L := by
  set Qc : ℂ[X] := Q.map (Int.castRingHom ℂ)
  have hQ_ne : Q ≠ 0 := fun h ↦ hQ0 (by simp [h])
  have hA_ne : (Q.leadingCoeff : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hQ_ne)
  have hroot_ne0 : ∀ r ∈ Qc.roots, r ≠ 0 := by
    intro r hr h0
    subst h0
    have hzero : Qc.eval 0 = 0 := (Polynomial.mem_roots (map_int_ne_zero hQ_ne)).1 hr
    have hzero' : ((Q.eval 0 : ℤ) : ℂ) = 0 := by simpa [Qc, Polynomial.eval_map_apply] using hzero
    exact hQ0 (Int.cast_eq_zero.1 hzero')
  have hroot_ne1 : ∀ r ∈ Qc.roots, r ≠ 1 := by
    intro r hr h1
    subst h1
    have hzero : Qc.eval 1 = 0 := (Polynomial.mem_roots (map_int_ne_zero hQ_ne)).1 hr
    have hzero' : ((Q.eval 1 : ℤ) : ℂ) = 0 := by simpa [Qc, Polynomial.eval_map_apply] using hzero
    exact hQ1 (Int.cast_eq_zero.1 hzero')
  have hroot_norm_pos : ∀ r ∈ Qc.roots, 0 < ‖r * (1 - r)‖ := fun r hr ↦
    norm_pos_iff.2 (mul_ne_zero (hroot_ne0 r hr) (sub_ne_zero.2 (hroot_ne1 r hr).symm))
  -- Sum the pointwise bound `U r + (1/2) log ‖r(1-r)‖ ≤ L` over all roots.
  have hsum_le : (Qc.roots.map fun r ↦ U r + (1 / 2 : ℝ) * Real.log ‖r * (1 - r)‖).sum ≤
      (Q.natDegree : ℝ) * L := by
    have h_msum : ∀ s : Multiset ℂ,
        (∀ r ∈ s, r ≠ 0 ∧ r ≠ 1) →
        (s.map fun r ↦ U r + (1 / 2 : ℝ) * Real.log ‖r * (1 - r)‖).sum ≤ (s.card : ℝ) * L := by
      intro s hs
      induction s using Multiset.induction_on with
      | empty => simp
      | cons a s ih =>
        have ha := hs a (Multiset.mem_cons_self a s)
        have hih := ih fun r hr ↦ hs r (Multiset.mem_cons_of_mem hr)
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add,
          Nat.cast_one]
        linarith [h_max a ha.1 ha.2, hih]
    have h1 := h_msum Qc.roots fun r hr ↦ ⟨hroot_ne0 r hr, hroot_ne1 r hr⟩
    rwa [card_roots_map_int] at h1
  have hsum_split : (Qc.roots.map fun r ↦ U r + (1 / 2 : ℝ) * Real.log ‖r * (1 - r)‖).sum =
      (Qc.roots.map U).sum + (1 / 2 : ℝ) * (Qc.roots.map fun r ↦ Real.log ‖r * (1 - r)‖).sum := by
    induction Qc.roots using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      simp only [Multiset.map_cons, Multiset.sum_cons]
      rw [ih]
      ring
  -- Log of the product inequality `1 ≤ ‖A‖^2 * ∏ ‖r(1-r)‖`.
  have hprod_log : (Qc.roots.map fun r ↦ Real.log ‖r * (1 - r)‖).sum =
      Real.log (Qc.roots.map fun r ↦ ‖r * (1 - r)‖).prod := by
    have h_ne0 : ∀ x ∈ Qc.roots.map fun r ↦ ‖r * (1 - r)‖, x ≠ 0 := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      exact (hroot_norm_pos r hr).ne'
    rw [Real.log_multiset_prod h_ne0, Multiset.map_map]
    rfl
  have hlog_ge0 : 0 ≤ Real.log ‖(Q.leadingCoeff : ℂ)‖ +
      (1 / 2 : ℝ) * (Qc.roots.map fun r ↦ Real.log ‖r * (1 - r)‖).sum := by
    have h1 := one_le_leadingCoeff_sq_mul_prod_roots hQ0 hQ1
    have hlog1 : 0 ≤ Real.log (‖(Q.leadingCoeff : ℂ)‖ ^ 2 *
        (Qc.roots.map fun r ↦ ‖r * (1 - r)‖).prod) := Real.log_nonneg h1
    have hprod_pos : 0 < (Qc.roots.map fun r ↦ ‖r * (1 - r)‖).prod :=
      Multiset.prod_pos fun x hx ↦ by
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
        exact hroot_norm_pos r hr
    rw [Real.log_mul (pow_ne_zero 2 (norm_pos_iff.2 hA_ne).ne') hprod_pos.ne',
      Real.log_pow, Nat.cast_ofNat, ← hprod_log] at hlog1
    linarith
  unfold polyScore
  linarith [hsum_le, hsum_split, hlog_ge0]

/-- Additivity of `polyScore` under multiplication of nonzero integer polynomials. -/
lemma polyScore_mul (U : ℂ → ℝ) {P Q : ℤ[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    polyScore U (P * Q) = polyScore U P + polyScore U Q := by
  unfold polyScore
  have hA : (P.leadingCoeff : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hP)
  have hB : (Q.leadingCoeff : ℂ) ≠ 0 := Int.cast_ne_zero.2 (Polynomial.leadingCoeff_ne_zero.2 hQ)
  rw [Polynomial.leadingCoeff_mul, Int.cast_mul, norm_mul,
    Real.log_mul (norm_pos_iff.2 hA).ne' (norm_pos_iff.2 hB).ne',
    Polynomial.map_mul, Polynomial.roots_mul (mul_ne_zero (map_int_ne_zero hP) (map_int_ne_zero hQ)),
    Multiset.map_add, Multiset.sum_add]
  ring

lemma polyScore_X (U : ℂ → ℝ) : polyScore U (X : ℤ[X]) = U 0 := by
  unfold polyScore
  simp [Polynomial.roots_X]

lemma polyScore_X_sub_one (U : ℂ → ℝ) : polyScore U (X - 1 : ℤ[X]) = U 1 := by
  unfold polyScore
  have hmap : ((X - 1 : ℤ[X]).map (Int.castRingHom ℂ)) = X - C (1 : ℂ) := by simp
  have hlc : (X - 1 : ℤ[X]).leadingCoeff = 1 := Polynomial.monic_X_sub_C (1 : ℤ) |>.leadingCoeff
  rw [hlc, hmap, Polynomial.roots_X_sub_C]
  simp

/-- **Complete Global Algebraic Bound (all nonzero `Q ∈ ℤ[X]`).**
Factoring out all endpoint roots `X^h` and `(X-1)^j`, every nonzero integer polynomial `Q ∈ ℤ[X]`
of arbitrary degree, coefficient height, and root locations satisfies `polyScore U Q ≤ Q.natDegree * e`. -/
theorem int_poly_potential_bound_all {U : ℂ → ℝ} {e L : ℝ}
    (hU0 : U 0 = e) (hU1 : U 1 = e) (hLe : L ≤ e)
    (h_max : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖ ≤ L)
    {Q : ℤ[X]} (hQ : Q ≠ 0) :
    polyScore U Q ≤ (Q.natDegree : ℝ) * e := by
  -- Strong induction on `Q.natDegree`.
  induction hd : Q.natDegree using Nat.strong_induction_on generalizing Q with
  | ind d ih =>
    by_cases hQ0 : Q.eval 0 = 0
    · -- `X ∣ Q` in `ℤ[X]`.
      have hdvd : (X : ℤ[X]) ∣ Q := by
        simpa using Polynomial.dvd_iff_isRoot.2 hQ0
      obtain ⟨R, rfl⟩ := hdvd
      have hR : R ≠ 0 := right_ne_zero_of_mul hQ
      have hdeg : (X * R).natDegree = R.natDegree + 1 := by
        rw [Polynomial.natDegree_mul X_ne_zero hR, Polynomial.natDegree_X, add_comm]
      have hR_lt : R.natDegree < d := by omega
      have hih := ih R.natDegree hR_lt hR rfl
      rw [polyScore_mul U X_ne_zero hR, polyScore_X, hU0, ← hd, hdeg, Nat.cast_add, Nat.cast_one]
      linarith
    · by_cases hQ1 : Q.eval 1 = 0
      · -- `(X - 1) ∣ Q` in `ℤ[X]`.
        have hdvd : (X - 1 : ℤ[X]) ∣ Q := by
          simpa using Polynomial.dvd_iff_isRoot.2 hQ1
        obtain ⟨R, rfl⟩ := hdvd
        have hX1_ne : (X - 1 : ℤ[X]) ≠ 0 := (Polynomial.monic_X_sub_C (1 : ℤ)).ne_zero
        have hR : R ≠ 0 := right_ne_zero_of_mul hQ
        have hdeg : ((X - 1 : ℤ[X]) * R).natDegree = R.natDegree + 1 := by
          rw [Polynomial.natDegree_mul hX1_ne hR,
            show (X - 1 : ℤ[X]).natDegree = 1 from Polynomial.natDegree_X_sub_C (1 : ℤ), add_comm]
        have hR_lt : R.natDegree < d := by omega
        have hih := ih R.natDegree hR_lt hR rfl
        rw [polyScore_mul U hX1_ne hR, polyScore_X_sub_one, hU1, ← hd, hdeg, Nat.cast_add,
          Nat.cast_one]
        linarith
      · -- Neither `0` nor `1` is a root: apply `int_poly_potential_bound_of_ne_zero`.
        have h1 := int_poly_potential_bound_of_ne_zero h_max hQ0 hQ1
        have h2 : (Q.natDegree : ℝ) * L ≤ (Q.natDegree : ℝ) * e :=
          mul_le_mul_of_nonneg_left hLe (Nat.cast_nonneg _)
        rw [← hd]
        exact h1.trans h2

end AlgebraicCore

/-! ### Section 2: Selberg Energy Function `V(u)` and Exact Derivatives -/

section SelbergEnergy

/-- Antiderivative of `s log s`: `F_ant(s) = (1/2) s^2 log s - (1/4) s^2` (with `F_ant(0) = 0`). -/
noncomputable def F_ant (s : ℝ) : ℝ :=
  if s = 0 then 0 else (1 / 2 : ℝ) * s ^ 2 * Real.log s - (1 / 4 : ℝ) * s ^ 2

/-- `J(t) = ∫_0^1 (t + y) log (t + y) dy = F_ant(t + 1) - F_ant(t)`. -/
noncomputable def J (t : ℝ) : ℝ := F_ant (t + 1) - F_ant t

/-- Derivative `J'(t) = (t + 1) log (t + 1) - t log t`. -/
noncomputable def J' (t : ℝ) : ℝ :=
  (t + 1) * Real.log (t + 1) - t * Real.log t

/-- Selberg weighted energy `V(u) = J(2u + 1) - 2 J(u) - J(0)`. -/
noncomputable def V (u : ℝ) : ℝ := J (2 * u + 1) - 2 * J u - J 0

/-- Derivative `V'(u) = 2 J'(2u + 1) - 2 J'(u)`. -/
noncomputable def V' (u : ℝ) : ℝ := 2 * J' (2 * u + 1) - 2 * J' u

/-- Endpoint potential `e(u) = V'(u) / 2`. -/
noncomputable def e_jac (u : ℝ) : ℝ := V' u / 2

/-- Logarithmic energy `I(u) = V(u) - u V'(u)`. -/
noncomputable def I_jac (u : ℝ) : ℝ := V u - u * V' u

/-- Equilibrium constant `F(u) = V(u) - (u / 2) V'(u)`. -/
noncomputable def F_jac (u : ℝ) : ℝ := V u - (u / 2) * V' u

/-- Interior maximum constant `L(u) = F(u) - (1 + u) log 2`. -/
noncomputable def L_jac (u : ℝ) : ℝ := F_jac u - (1 + u) * Real.log 2

/-- Pritsker coefficient `B_jac(u) = 2 V(u) / (4 u + 3)`. -/
noncomputable def B_jac (u : ℝ) : ℝ := 2 * V u / (4 * u + 3)

/-- Optimality residual `g(u) = (4u + 3) V'(u) - 4 V(u)`. -/
noncomputable def g_opt (u : ℝ) : ℝ := (4 * u + 3) * V' u - 4 * V u

lemma hasDerivAt_F_ant {s : ℝ} (hs : 0 < s) :
    HasDerivAt F_ant (s * Real.log s) s := by
  have h_eq : F_ant =ᶠ[nhds s] fun x ↦ (1 / 2 : ℝ) * x ^ 2 * Real.log x - (1 / 4 : ℝ) * x ^ 2 := by
    filter_upwards [lt_mem_nhds hs] with x hx
    simp [F_ant, hx.ne']
  refine HasDerivAt.congr_of_eventuallyEq ?_ h_eq
  have h1 : HasDerivAt (fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2) ((1 / 2 : ℝ) * (2 * s ^ 1)) s :=
    (hasDerivAt_pow 2 s).const_mul (1 / 2 : ℝ)
  have h2 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log hs.ne'
  have h3 : HasDerivAt (fun x : ℝ ↦ (1 / 4 : ℝ) * x ^ 2) ((1 / 4 : ℝ) * (2 * s ^ 1)) s :=
    (hasDerivAt_pow 2 s).const_mul (1 / 4 : ℝ)
  have hmul := h1.mul h2
  have hsub := hmul.sub h3
  convert hsub using 1
  field_simp [hs.ne']
  ring

lemma hasDerivAt_J {t : ℝ} (ht : 0 < t) : HasDerivAt J (J' t) t := by
  have h1 : HasDerivAt (fun x ↦ F_ant (x + 1)) (((t + 1) * Real.log (t + 1)) * 1) t :=
    (hasDerivAt_F_ant (by linarith)).comp t ((hasDerivAt_id t).add_const 1)
  have h2 : HasDerivAt F_ant (t * Real.log t) t := hasDerivAt_F_ant ht
  exact (h1.sub h2).congr_deriv (by unfold J'; ring)

lemma hasDerivAt_V {u : ℝ} (hu : 0 < u) : HasDerivAt V (V' u) u := by
  have h1 : HasDerivAt (fun x ↦ J (2 * x + 1)) (J' (2 * u + 1) * 2) u := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x + 1) 2 u := by
      simpa using ((hasDerivAt_id u).const_mul 2).add_const 1
    exact (hasDerivAt_J (by linarith)).comp u hlin
  have h2 : HasDerivAt (fun x ↦ 2 * J x) (2 * J' u) u := (hasDerivAt_J hu).const_mul 2
  have h3 : HasDerivAt (fun _ : ℝ ↦ J 0) 0 u := hasDerivAt_const u (J 0)
  exact ((h1.sub h2).sub h3).congr_deriv (by unfold V'; ring)

lemma continuousOn_g_opt : ContinuousOn g_opt (Set.Icc (39 / 100 : ℝ) (40 / 100)) := by
  have hpos : ∀ u ∈ Set.Icc (39 / 100 : ℝ) (40 / 100), 0 < u := fun u hu ↦ by linarith [hu.1]
  have hV : ContinuousOn V (Set.Icc (39 / 100 : ℝ) (40 / 100)) :=
    fun u hu ↦ (hasDerivAt_V (hpos u hu)).continuousAt.continuousWithinAt
  have hV' : ContinuousOn V' (Set.Icc (39 / 100 : ℝ) (40 / 100)) := by
    unfold V' J'
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_)
      · exact (continuousOn_const.mul continuousOn_id |>.add continuousOn_const |>.add continuousOn_const).mul
          (Real.continuousOn_log.comp (by fun_prop) fun u hu ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hu.1])
      · exact (continuousOn_const.mul continuousOn_id |>.add continuousOn_const).mul
          (Real.continuousOn_log.comp (by fun_prop) fun u hu ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hu.1])
    · refine ContinuousOn.mul continuousOn_const (ContinuousOn.sub ?_ ?_)
      · exact (continuousOn_id.add continuousOn_const).mul
          (Real.continuousOn_log.comp (by fun_prop) fun u hu ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hu.1])
      · exact continuousOn_id.mul
          (Real.continuousOn_log.comp continuousOn_id fun u hu ↦ by
            simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; linarith [hu.1])
  unfold g_opt
  exact ((continuousOn_const.mul continuousOn_id |>.add continuousOn_const).mul hV').sub
    (continuousOn_const.mul hV)

/-- At any root `u_* > 0` of `g_opt`, `e_jac(u_*) = (2/3) I_jac(u_*) = B_jac(u_*)`. -/
lemma stationary_identities {u : ℝ} (hu : 0 < u) (hg : g_opt u = 0) :
    e_jac u = B_jac u ∧ (2 / 3 : ℝ) * I_jac u = B_jac u := by
  have hden : (4 * u + 3 : ℝ) ≠ 0 := by linarith
  have hV' : V' u = 4 * V u / (4 * u + 3) := by
    unfold g_opt at hg
    field_simp [hden]
    linarith
  constructor
  · unfold e_jac B_jac
    rw [hV']
    field_simp [hden]
    ring
  · unfold I_jac B_jac
    rw [hV']
    field_simp [hden]
    ring

end SelbergEnergy

/-! ### Section 3: Kernel-Certified Rational Logarithm Bounds & Explicit Witnesses -/

section RationalBounds

/-- Elementary certified two-sided Taylor bound for `log ((1 + x) / (1 - x))` on `(0, 1)`. -/
lemma log_one_add_div_one_sub_bounds {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    2 * (x + x ^ 3 / 3 + x ^ 5 / 5) ≤ Real.log ((1 + x) / (1 - x)) ∧
    Real.log ((1 + x) / (1 - x)) ≤
      2 * (x + x ^ 3 / 3 + x ^ 5 / 5 + x ^ 7 / (7 * (1 - x ^ 2))) := by
  -- Lower bound: derivative of `log ((1+t)/(1-t)) - 2(t + t^3/3 + t^5/5)` is `2 t^6 / (1 - t^2) ≥ 0`.
  have h_deriv_log : ∀ t ∈ Set.Icc (0 : ℝ) x,
      HasDerivAt (fun y ↦ Real.log ((1 + y) / (1 - y))) (2 / (1 - t ^ 2)) t := by
    intro t ht
    have ht1 : 1 - t ≠ 0 := by linarith [ht.2]
    have ht2 : 1 + t ≠ 0 := by linarith [ht.1]
    have hq : HasDerivAt (fun y : ℝ ↦ (1 + y) / (1 - y)) (2 / (1 - t) ^ 2) t := by
      have hnum : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id t)).congr_deriv (by ring)
      have hden : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring)
      exact (hnum.div hden ht1).congr_deriv (by ring)
    have hpos : (1 + t) / (1 - t) ≠ 0 := div_ne_zero ht2 ht1
    refine ((Real.hasDerivAt_log hpos).comp t hq).congr_deriv ?_
    have hfac : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
    rw [hfac]
    field_simp [ht1, ht2]
  have h_deriv_p5 : ∀ t : ℝ,
      HasDerivAt (fun y : ℝ ↦ 2 * (y + y ^ 3 / 3 + y ^ 5 / 5)) (2 * (1 + t ^ 2 + t ^ 4)) t := by
    intro t
    have h1 : HasDerivAt (fun y : ℝ ↦ y) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 3) (3 * t ^ 2 / 3) t := by
      simpa using (hasDerivAt_pow 3 t).div_const (3 : ℝ)
    have h5 : HasDerivAt (fun y : ℝ ↦ y ^ 5 / 5) (5 * t ^ 4 / 5) t := by
      simpa using (hasDerivAt_pow 5 t).div_const (5 : ℝ)
    have hsum : HasDerivAt (fun y : ℝ ↦ 2 * (y + y ^ 3 / 3 + y ^ 5 / 5))
        (2 * (1 + 3 * t ^ 2 / 3 + 5 * t ^ 4 / 5)) t := ((h1.add h3).add h5).const_mul 2
    convert hsum using 1
    ring
  constructor
  · let f : ℝ → ℝ := fun y ↦ Real.log ((1 + y) / (1 - y)) - 2 * (y + y ^ 3 / 3 + y ^ 5 / 5)
    have hf0 : f 0 = 0 := by simp [f]
    have h_deriv_f : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt f (2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4)) t :=
      fun t ht ↦ (h_deriv_log t ht).sub (h_deriv_p5 t)
    have hmono : MonotoneOn f (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht ↦ (h_deriv_f t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (h_deriv_f t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have ht' : t ∈ Set.Icc 0 x := interior_subset ht
      rw [(h_deriv_f t ht').deriv]
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      have hdiff : 2 / (1 - t ^ 2) - 2 * (1 + t ^ 2 + t ^ 4) = 2 * t ^ 6 / (1 - t ^ 2) := by
        field_simp [h1mt2.ne']
        ring
      rw [hdiff]
      positivity
    have hfx := hmono (Set.left_mem_Icc.2 hx0.le) (Set.right_mem_Icc.2 hx0.le) hx0.le
    simp only [hf0, f] at hfx
    linarith
  · -- Upper bound: on `[0, x]`, `2 t^6 / (1 - t^2) ≤ 2 t^6 / (1 - x^2)` = deriv of `2 t^7 / (7 (1 - x^2))`.
    let g : ℝ → ℝ := fun y ↦
      2 * (y + y ^ 3 / 3 + y ^ 5 / 5) + 2 * (y ^ 7 / (7 * (1 - x ^ 2))) -
        Real.log ((1 + y) / (1 - y))
    have hg0 : g 0 = 0 := by simp [g]
    have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
    have h_deriv_g : ∀ t ∈ Set.Icc (0 : ℝ) x,
        HasDerivAt g (2 * (1 + t ^ 2 + t ^ 4) + 2 * (t ^ 6 / (1 - x ^ 2)) - 2 / (1 - t ^ 2)) t := by
      intro t ht
      have h7 : HasDerivAt (fun y : ℝ ↦ 2 * (y ^ 7 / (7 * (1 - x ^ 2))))
          (2 * (t ^ 6 / (1 - x ^ 2))) t := by
        have hp7 : HasDerivAt (fun y : ℝ ↦ y ^ 7) (7 * t ^ 6) t := by
          simpa using hasDerivAt_pow 7 t
        convert (hp7.div_const (7 * (1 - x ^ 2))).const_mul 2 using 1
        field_simp [h1mx2.ne']
      exact ((h_deriv_p5 t).add h7).sub (h_deriv_log t ht)
    have hmono : MonotoneOn g (Set.Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        (fun t ht ↦ (h_deriv_g t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (h_deriv_g t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ ?_)
      have ht' : t ∈ Set.Icc 0 x := interior_subset ht
      rw [(h_deriv_g t ht').deriv]
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      have hdiff : 2 * (1 + t ^ 2 + t ^ 4) + 2 * (t ^ 6 / (1 - x ^ 2)) - 2 / (1 - t ^ 2) =
          2 * t ^ 6 * (x ^ 2 - t ^ 2) / ((1 - x ^ 2) * (1 - t ^ 2)) := by
        field_simp [h1mx2.ne', h1mt2.ne']
        ring
      rw [hdiff]
      have hx2t2 : 0 ≤ x ^ 2 - t ^ 2 := by nlinarith [ht'.1, ht'.2]
      positivity
    have hgx := hmono (Set.left_mem_Icc.2 hx0.le) (Set.right_mem_Icc.2 hx0.le) hx0.le
    simp only [hg0, g] at hgx
    linarith

/-- Kernel-certified bounds on `log 2`, `log 3`, `log 5`, `log 7`. -/
lemma log2_bounds : (0.69314 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 0.69316 := by
  have h43 := log_one_add_div_one_sub_bounds (x := (1 / 7 : ℝ)) (by norm_num) (by norm_num)
  have h98 := log_one_add_div_one_sub_bounds (x := (1 / 17 : ℝ)) (by norm_num) (by norm_num)
  have h43_eq : (1 + (1 / 7 : ℝ)) / (1 - 1 / 7) = 4 / 3 := by norm_num
  have h98_eq : (1 + (1 / 17 : ℝ)) / (1 - 1 / 17) = 9 / 8 := by norm_num
  rw [h43_eq] at h43
  rw [h98_eq] at h98
  have h2_id : Real.log 2 = 2 * Real.log (4 / 3) + Real.log (9 / 8) := by
    have hsq : (2 : ℝ) * Real.log (4 / 3) = Real.log ((4 / 3 : ℝ) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [hsq, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h2_id]
  constructor <;> linarith

lemma log3_bounds : (1.09859 : ℝ) ≤ Real.log 3 ∧ Real.log 3 ≤ 1.09864 := by
  have h2 := log2_bounds
  have h32 := log_one_add_div_one_sub_bounds (x := (1 / 5 : ℝ)) (by norm_num) (by norm_num)
  have h32_eq : (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = 3 / 2 := by norm_num
  rw [h32_eq] at h32
  have h3_id : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h3_id]
  constructor <;> linarith

lemma log5_bounds : (1.60940 : ℝ) ≤ Real.log 5 ∧ Real.log 5 ≤ 1.60947 := by
  have h2 := log2_bounds
  have h54 := log_one_add_div_one_sub_bounds (x := (1 / 9 : ℝ)) (by norm_num) (by norm_num)
  have h54_eq : (1 + (1 / 9 : ℝ)) / (1 - 1 / 9) = 5 / 4 := by norm_num
  rw [h54_eq] at h54
  have h5_id : Real.log 5 = 2 * Real.log 2 + Real.log (5 / 4) := by
    have hsq : (2 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [hsq, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h5_id]
  constructor <;> linarith

lemma log7_bounds : (1.94587 : ℝ) ≤ Real.log 7 ∧ Real.log 7 ≤ 1.94596 := by
  have h5 := log5_bounds
  have h75 := log_one_add_div_one_sub_bounds (x := (1 / 6 : ℝ)) (by norm_num) (by norm_num)
  have h75_eq : (1 + (1 / 6 : ℝ)) / (1 - 1 / 6) = 7 / 5 := by norm_num
  rw [h75_eq] at h75
  have h7_id : Real.log 7 = Real.log 5 + Real.log (7 / 5) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h7_id]
  constructor <;> linarith

/-- Explicit rational-witness bounds at `u = 2/5`:
`0 ≤ L(2/5) ≤ e(2/5) < 993/1000` and `(2/3) * I(2/5) < 993/1000 < 1`. -/
theorem rational_witness_two_fifths :
    0 ≤ L_jac (2 / 5) ∧ L_jac (2 / 5) ≤ e_jac (2 / 5) ∧
    e_jac (2 / 5) < 993 / 1000 ∧ (2 / 3 : ℝ) * I_jac (2 / 5) < 993 / 1000 := by
  have h2 := log2_bounds
  have h3 := log3_bounds
  have h5 := log5_bounds
  have h7 := log7_bounds
  -- Reduce `V(2/5)` and `V'(2/5)` to linear combinations of `log 2, log 3, log 5, log 7`.
  have hlog25 : Real.log (2 / 5 : ℝ) = Real.log 2 - Real.log 5 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog75 : Real.log (7 / 5 : ℝ) = Real.log 7 - Real.log 5 :=
    Real.log_div (by norm_num) (by norm_num)
  have hlog95 : Real.log (9 / 5 : ℝ) = 2 * Real.log 3 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ 2 by norm_num,
      Real.log_pow, Nat.cast_ofNat]
  have hlog145 : Real.log (14 / 5 : ℝ) = Real.log 2 + Real.log 7 - Real.log 5 := by
    rw [Real.log_div (by norm_num) (by norm_num), show (14 : ℝ) = 2 * 7 by norm_num,
      Real.log_mul (by norm_num) (by norm_num)]
  have hV_eq : V (2 / 5) =
      (98 / 25 : ℝ) * (Real.log 2 + Real.log 7 - Real.log 5) -
      (81 / 50 : ℝ) * (2 * Real.log 3 - Real.log 5) -
      (49 / 25 : ℝ) * (Real.log 7 - Real.log 5) +
      (4 / 25 : ℝ) * (Real.log 2 - Real.log 5) := by
    unfold V J F_ant
    norm_num [hlog25, hlog75, hlog95, hlog145]
    ring
  have hV'_eq : V' (2 / 5) =
      (28 / 5 : ℝ) * (Real.log 2 + Real.log 7 - Real.log 5) -
      (18 / 5 : ℝ) * (2 * Real.log 3 - Real.log 5) -
      (14 / 5 : ℝ) * (Real.log 7 - Real.log 5) +
      (4 / 5 : ℝ) * (Real.log 2 - Real.log 5) := by
    unfold V' J'
    norm_num [hlog25, hlog75, hlog95, hlog145]
    ring
  unfold L_jac F_jac e_jac I_jac
  rw [hV_eq, hV'_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

end RationalBounds

/-! ### Section 4: Master Theorems Solving Pritsker Problem 1.4 -/

section MainTheorems

/-- **Main Theorem 1 (Explicit Rational-Witness Proof of `sup_w B(w) < 1`).**
Using the single explicit Jacobi test measure at `u = 2/5`, EVERY integer polynomial-type weight
`w = ∏_{i ∈ s} |Q_i|^{a_i}` (arbitrary finite set `s`, arbitrary degrees, arbitrary `α ≥ 0`)
whose weighted energy satisfies the variational inequality against `μ_{2/5}` obeys
`2 V_w / (4 α + 3) < 993 / 1000 < 1`. -/
theorem pritsker_sup_lt_one_rational_witness
    {ι : Type*} (s : Finset ι) (Q : ι → ℤ[X]) (a : ι → ℝ)
    (hQ : ∀ i ∈ s, Q i ≠ 0) (ha : ∀ i ∈ s, 0 ≤ a i)
    {U : ℂ → ℝ}
    (hU0 : U 0 = e_jac (2 / 5)) (hU1 : U 1 = e_jac (2 / 5))
    (h_max : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖ ≤ L_jac (2 / 5))
    {V_w : ℝ}
    (h_var : V_w ≤ I_jac (2 / 5) + 2 * ∑ i ∈ s, a i * polyScore U (Q i)) :
    let α : ℝ := ∑ i ∈ s, a i * (Q i).natDegree
    2 * V_w / (4 * α + 3) < 993 / 1000 := by
  dsimp only
  set α : ℝ := ∑ i ∈ s, a i * (Q i).natDegree
  have hα : 0 ≤ α := Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (Nat.cast_nonneg _)
  have hden : 0 < 4 * α + 3 := by linarith
  obtain ⟨hL0, hLe, he_lt, hI_lt⟩ := rational_witness_two_fifths
  have hsum_le : ∑ i ∈ s, a i * polyScore U (Q i) ≤ α * e_jac (2 / 5) := by
    calc ∑ i ∈ s, a i * polyScore U (Q i)
        ≤ ∑ i ∈ s, a i * ((Q i).natDegree * e_jac (2 / 5)) :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left
              (int_poly_potential_bound_all hU0 hU1 hLe h_max (hQ i hi)) (ha i hi)
      _ = (∑ i ∈ s, a i * (Q i).natDegree) * e_jac (2 / 5) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2Vw : 2 * V_w < (993 / 1000 : ℝ) * (4 * α + 3) := by
    have h1 : 2 * V_w ≤ 2 * I_jac (2 / 5) + 4 * α * e_jac (2 / 5) := by linarith
    have h2 : 2 * I_jac (2 / 5) < 3 * (993 / 1000 : ℝ) := by linarith
    have h3 : 4 * α * e_jac (2 / 5) ≤ 4 * α * (993 / 1000 : ℝ) :=
      mul_le_mul_of_nonneg_left he_lt.le (by linarith)
    linarith
  exact (div_lt_iff₀ hden).2 h2Vw

/-- **Main Theorem 2 (Conditional Global Upper Bound at `u_*`).**
Given a stationary exponent `u_* > 0` where `g_opt u_* = 0` and `L_jac u_* ≤ B_jac u_*`, together
with the potential bounds (`hU0`, `hU1`, `h_max`) and variational inequality (`h_var`),
`2 V_w / (4 α + 3) ≤ B_jac u_*` for the closed-form quantity `B_jac u_*`. -/
theorem pritsker_problem_1_4_global_max
    {u_star : ℝ} (hu : 0 < u_star) (hg : g_opt u_star = 0)
    (hL_le : L_jac u_star ≤ B_jac u_star)
    {ι : Type*} (s : Finset ι) (Q : ι → ℤ[X]) (a : ι → ℝ)
    (hQ : ∀ i ∈ s, Q i ≠ 0) (ha : ∀ i ∈ s, 0 ≤ a i)
    {U : ℂ → ℝ}
    (hU0 : U 0 = e_jac u_star) (hU1 : U 1 = e_jac u_star)
    (h_max : ∀ z : ℂ, z ≠ 0 → z ≠ 1 → U z + (1 / 2 : ℝ) * Real.log ‖z * (1 - z)‖ ≤ L_jac u_star)
    {V_w : ℝ}
    (h_var : V_w ≤ I_jac u_star + 2 * ∑ i ∈ s, a i * polyScore U (Q i)) :
    let α : ℝ := ∑ i ∈ s, a i * (Q i).natDegree
    2 * V_w / (4 * α + 3) ≤ B_jac u_star := by
  dsimp only
  set α : ℝ := ∑ i ∈ s, a i * (Q i).natDegree
  have hα : 0 ≤ α := Finset.sum_nonneg fun i hi ↦ mul_nonneg (ha i hi) (Nat.cast_nonneg _)
  have hden : 0 < 4 * α + 3 := by linarith
  obtain ⟨he_eq, hI_eq⟩ := stationary_identities hu hg
  have hLe : L_jac u_star ≤ e_jac u_star := hL_le.trans_eq he_eq.symm
  have hsum_le : ∑ i ∈ s, a i * polyScore U (Q i) ≤ α * B_jac u_star := by
    calc ∑ i ∈ s, a i * polyScore U (Q i)
        ≤ ∑ i ∈ s, a i * ((Q i).natDegree * e_jac u_star) :=
          Finset.sum_le_sum fun i hi ↦
            mul_le_mul_of_nonneg_left
              (int_poly_potential_bound_all hU0 hU1 hLe h_max (hQ i hi)) (ha i hi)
      _ = α * B_jac u_star := by
          rw [he_eq, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
  have h2Vw : 2 * V_w ≤ B_jac u_star * (4 * α + 3) := by
    have hI : 2 * I_jac u_star = 3 * B_jac u_star := by linarith
    linarith
  exact (div_le_iff₀ hden).2 h2Vw

end MainTheorems

end PritskerProblem14

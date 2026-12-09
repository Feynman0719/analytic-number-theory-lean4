import QuadTwistFinal
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.LSeries.Deriv

open Filter Asymptotics ArithmeticFunction
open scoped BigOperators
namespace QuadTwistPrimeExist

private instance primeNeZero (d : Nat.Primes) : NeZero d.val := ⟨d.property.ne_zero⟩

private theorem prime_count_not_bigO {N : ℕ} [NeZero N] (a : ZMod N) (ha : IsUnit a)
    (e : ℝ) (he : 0 ≤ e) (he' : e < 1) :
    ¬ (fun X : ℕ ↦ (((Finset.Icc 1 X).filter
      (fun p : ℕ ↦ p.Prime ∧ (p : ZMod N) = a)).card : ℝ)) =O[atTop]
        (fun X ↦ (X : ℝ) ^ e) := by
  classical
  intro h
  let f (n : ℕ) : ℝ := if n.Prime ∧ (n : ZMod N) = a then 1 else 0
  have hf (n : ℕ) : 0 ≤ f n := by dsimp [f]; split <;> norm_num
  have hsum : (fun X ↦ ∑ n ∈ Finset.Icc 1 X, f n) =O[atTop] fun X ↦ (X : ℝ) ^ e := by
    simpa [f, Finset.sum_boole] using h
  obtain ⟨y, hey, hy⟩ := exists_between he'
  have hs := LSeriesSummable_of_sum_norm_bigO_and_nonneg (s := (y : ℂ)) hsum hf he
    (by simpa using hey)
  let g (n : ℕ) := if n.Prime then vonMangoldt.residueClass a n else 0
  have hg : (fun n ↦ (g n : ℂ)) = LSeries.logMul (fun n ↦ (f n : ℂ)) := by
    funext n
    by_cases hp : n.Prime <;> by_cases hc : (n : ZMod N) = a <;>
      simp [g, f, LSeries.logMul, hp, hc, vonMangoldt.residueClass, Set.indicator,
        vonMangoldt_apply_prime, ← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
  apply vonMangoldt.not_summable_residueClass_prime_div ha
  have hb : LSeries.abscissaOfAbsConv (fun n ↦ (g n : ℂ)) < (1 : ℝ) := by
    rw [hg, LSeries.abscissaOfAbsConv_logMul]
    exact hs.abscissaOfAbsConv_le.trans_lt (by exact_mod_cast hy)
  simpa [g] using LSeries.summable_real_of_abscissaOfAbsConv_lt hb

/-- A single odd prime in the specified class works for every character and every point. -/
theorem exists_prime_quadTwist_ne_zero (N : ℕ) [NeZero N] (a : ZMod N) (ha : IsUnit a)
    (H β : ℝ) (hH : 0 ≤ H) (hβ : 1/2 < β) :
    ∃ d : Nat.Primes, 2 < d.val ∧ (d.val : ZMod N) = a ∧
      ∀ (ξ : DirichletCharacter ℂ N) (ρ : ℂ), β ≤ ρ.re → |ρ.im| ≤ H →
        (QuadTwistFinal.quadTwist ξ d.val).LFunction ρ ≠ 0 := by
  classical
  let h := min (β - 1/2) (1/4)
  have hh : 0 < h := lt_min (by linarith) (by norm_num)
  have hquarter : h ≤ 1/4 := min_le_right ..
  have hβ' : 1/2+h ≤ β := by have := min_le_left (β-1/2) (1/4 : ℝ); dsimp [h]; linarith
  let η := h / (3-2*h) / 2
  have hden : 0 < 3-2*h := by linarith
  have hη : 0 < η := by dsimp [η]; positivity
  let e := 1-h/(3-2*h)+η
  have he : 0 ≤ e := by
    have : h/(3-2*h) < 1 := (div_lt_one hden).mpr (by linarith)
    dsimp [e]; linarith
  have he' : e < 1 := by dsimp [e, η] at *; linarith
  obtain ⟨C, hC, hbound⟩ := QuadTwistFinal.card_bad_quadTwist_le N H hH hh (by linarith) hη
  by_contra hn
  apply prime_count_not_bigO a ha e he he'
  apply Asymptotics.IsBigO.of_bound (C+1)
  filter_upwards [hbound, eventually_ge_atTop 1] with X hX h1
  let P := (Finset.Icc 1 X).filter (fun p : ℕ ↦ p.Prime ∧ (p : ZMod N) = a)
  let B := QuadTwistFinal.badDiscriminants a H h X
  have hsub : P ⊆ insert 2 B := by
    intro p hp
    obtain ⟨hx, hprime, ha'⟩ := Finset.mem_filter.mp hp
    by_cases hp2 : p = 2
    · simp [hp2]
    apply Finset.mem_insert_of_mem
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ioc.mpr ⟨hprime.one_lt, (Finset.mem_Icc.mp hx).2⟩,
      hprime.odd_of_ne_two hp2, hprime.squarefree, ha', hprime.ne_zero, ?_⟩
    let d : Nat.Primes := ⟨p, hprime⟩
    let _ : NeZero d.val := ⟨hprime.ne_zero⟩
    have hall : ¬ (∀ (ξ : DirichletCharacter ℂ N) (ρ : ℂ),
        β ≤ ρ.re → |ρ.im| ≤ H → (QuadTwistFinal.quadTwist ξ d.val).LFunction ρ ≠ 0) := fun good ↦
      hn ⟨d, show 2 < p by have := hprime.two_le; omega, ha', good⟩
    push Not at hall
    obtain ⟨ξ, ρ, hρ, him, hz⟩ := hall
    exact ⟨ξ, ρ, hβ'.trans hρ, him, hz⟩
  have hcard : (P.card : ℝ) ≤ B.card + 1 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_insert_le ..)
  have hpow : 1 ≤ (X : ℝ)^e := Real.one_le_rpow (by exact_mod_cast h1) he
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  change (P.card : ℝ) ≤ (C+1)*(X:ℝ)^e
  have hb : (B.card : ℝ) ≤ C*(X:ℝ)^e := hX a
  linarith

end QuadTwistPrimeExist
#print axioms QuadTwistPrimeExist.exists_prime_quadTwist_ne_zero

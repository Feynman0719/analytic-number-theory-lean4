import SharpMean
open Complex ArithmeticFunction MeasureTheory
noncomputable section
set_option autoImplicit false
namespace Stage4Certificate

/-- The cutoff and Dirichlet power are written in the conventions of the paper. -/
def M (K : ℕ) (s : ℂ) := ∑ n ∈ Finset.Icc 1 K, (moebius n:ℂ)/(n:ℂ)^s

private theorem match_cut (X : ℕ) (s : ℂ) : Ingham.mollifier X s = M (X+1) s := by
  rw [Ingham.mollifier_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have hp := (Finset.mem_Icc.mp hn).1
  have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast (by omega : n≠0)
  rw [Ingham.wave,Complex.cpow_def_of_ne_zero hn',Complex.natCast_log,neg_mul,Complex.exp_neg,div_eq_mul_inv]

theorem paper_cutoff_and_shift (δ : ℝ) (hd : 0<δ) : ∃ A B : ℝ, 0<A ∧ 0<B ∧
    ∀ K : ℕ, 2≤K → ∀ T e : ℝ, 0≤T →
    (∫ t in e..T+e, ‖M K ((1/2:ℝ)+t*I)‖^2) ≤ A*(T+K)*Real.log K ∧
    (∫ t in e..T+e, ‖riemannZeta ((1+δ/Real.log K:ℝ)+t*I)*
      M K ((1+δ/Real.log K:ℝ)+t*I)-1‖^2) ≤ B*(1+T/K)*(Real.log K)^2 := by
  obtain ⟨A,B,hA,hB,means⟩ := Ingham.rectangle_means δ hd
  refine ⟨A,B,hA,hB,?_⟩
  intro K hk T e ht
  obtain ⟨X,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K≠0)
  simpa only [Ingham.remainderK,match_cut,Nat.cast_succ] using means X hk T e ht
#print axioms match_cut
#print axioms paper_cutoff_and_shift
end Stage4Certificate

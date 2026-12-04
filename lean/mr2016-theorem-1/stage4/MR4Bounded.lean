import MR4Proposition

noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
namespace MR2016

/-- The printed function hypotheses on positive integers, including f identically
zero. No convention at 0 or normalization at 1 is needed. -/
theorem proposition_one {η : ℝ} (ep : 0<η) (eu : η<1/6) :
    ∃ C : ℝ, 0<C ∧ ∀ᶠ X : ℝ in atTop, ∀ (P Q : ℕ → ℝ) (J : ℕ), SectionTwo X η P Q J →
    ∀ f : ℕ → ℝ, (∀ n : ℕ, 0 < n → |f n|≤1) →
    (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m*n)=f m*f n) →
    ∀ T : ℝ, 0≤T →
    (∫ t in (Real.log X)^((1:ℝ)/15)..T, ‖mainPoly X t (paperBlocks J P Q) f‖^2) ≤
    C*(T*Q 1/X+1)*((Real.log (Q 1))^((1:ℝ)/3)/(P 1)^((1:ℝ)/6-η)+(Real.log X)^(-(1/50):ℝ)) := by
  obtain ⟨C,cp,H⟩ := section_eight_proposition_one ep eu
  refine ⟨C,cp,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℝ)] with X H x1
  intro P Q J s f fb fm T tp
  by_cases norm : f 1=1
  · exact H P Q J s f ⟨norm,fm,fb⟩ T tp
  have zero (n : ℕ) (hn : 0 < n) : f n=0 := by
    have eq := fm 1 n Nat.one_pos hn (Nat.coprime_one_left _)
    rw [one_mul] at eq
    exact (mul_eq_zero.mp (show (f 1-1)*f n=0 by linarith)).resolve_left (sub_ne_zero.mpr norm)
  have xp := zero_lt_one.trans_le x1
  have val (t : ℝ) : mainPoly X t (paperBlocks J P Q) f=0 := by
    unfold mainPoly dyadicF
    apply Finset.sum_eq_zero; intro n hn
    change n∈dyadicNaturals X at hn
    have npos := Nat.cast_pos.mp (xp.trans_le ((mem_dyadic _ xp.le n).mp hn).1)
    simp [sift,zero n npos]
  have pq := s.endpoints 1 le_rfl (by have := s.nonempty; omega)
  have qp := zero_lt_one.trans_le (pq.1.trans pq.2)
  have pp := zero_lt_one.trans_le pq.1
  have ln := Real.log_nonneg (pq.1.trans pq.2)
  have L := Real.log_nonneg x1
  simp_rw [val]; simp only [norm_zero,zero_pow (by decide : 2≠0),intervalIntegral.integral_zero]
  positivity
end MR2016

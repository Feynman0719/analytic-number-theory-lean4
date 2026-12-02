import MR4RamarePoly
import MR4MainRanges

noncomputable section
set_option autoImplicit false
open Finset Complex
namespace MR2016

lemma repeated_bound (X lo hi : ℝ) (xp : 0<X) (hhi : 0≤hi) (B : List (ℝ × ℝ)) (f : ℕ → ℝ)
    (hf : PositiveMultiplicative f) {n : ℕ} (hn : n∈dyadicNaturals X) :
    ‖repeatedCoeff lo hi B f n‖≤2 := by
  let g := fun n : ℕ => if n=0 then 0 else f n
  have eq {k : ℕ} (hk : 0<k) : g k=f k := ite_eq_right hk.ne'
  have ng (n : ℕ) : |g n|≤1 := by
    by_cases z : n=0
    · simp [g,z]
    · rw [eq (Nat.pos_of_ne_zero z)]; exact hf.2.2 _ (Nat.pos_of_ne_zero z)
  have ns (A : List (ℝ × ℝ)) (n : ℕ) : ‖(sift A g n:ℂ)‖≤1 := by
    rw [Complex.norm_real,Real.norm_eq_abs]; unfold sift; split <;> simp [ng]
  let P := intervalPrimes lo hi
  have np := Nat.cast_pos.mp (xp.trans_le ((mem_dyadic _ xp.le n).mp hn).1)
  have eql : repeatedCoeff lo hi B f n=repeatedCoeff lo hi B g n := by
    unfold repeatedCoeff squareRemainder
    apply Finset.sum_congr rfl; intro p h
    obtain ⟨hp,dv⟩ := Finset.mem_filter.mp h
    have pp := ((mem_intervalPrimes hhi).mp hp).1.pos
    have mp := Nat.div_pos (Nat.le_of_dvd np dv) pp
    simp only [squareCorrection,sift,eq pp,eq mp,eq (Nat.mul_pos pp mp)]
  rw [eql]
  exact norm_squareRemainder_le P (fun p h => ((mem_intervalPrimes hhi).mp h).1) _ _ _ (ns _) (ns _)
    (fun p _ => by simpa only [Complex.norm_real,Real.norm_eq_abs] using ng p) n

/-- Uniform real-X form of the repeated-prime error of the Ramaré decomposition. -/
theorem ramare_repeat_mean : ∃ C : ℝ, 0<C ∧ ∀ X lo hi T : ℝ, 0<X → 0<lo → 0≤hi → 0≤T →
    ∀ (B : List (ℝ × ℝ)) (f : ℕ → ℝ), PositiveMultiplicative f →
    (∫ t in (-T)..T, ‖dirBlock (dyadicNaturals X) (repeatedCoeff lo hi B f) t‖^2) ≤ C*(1+T/X)/lo := by
  classical
  obtain ⟨K,kp,M⟩ := dirBlock_mean
  refine ⟨32*(K+1),by positivity,?_⟩
  intro X lo hi T xp lop hip tp B f hf
  let P := intervalPrimes lo hi
  let S := dyadicNaturals X
  let N := ⌊2*X⌋₊
  let E := P.biUnion (fun p => (Finset.range (N+1)).filter (fun n => n≠0 ∧ p*p∣n))
  have ir {n : ℕ} (h : n∈S) := (mem_dyadic _ xp.le n).mp h
  have sub : S ⊆ Finset.Icc 1 N := fun n h => Finset.mem_Icc.mpr ⟨Nat.cast_pos.mp (xp.trans_le (ir h).1),Nat.le_floor (ir h).2⟩
  have tail := block_divisor_tail ∅ (by simp) P lo lop (fun p h => ((mem_intervalPrimes hip).mp h).2.1)
  simp only [blockDivisors,Finset.filter_empty,Finset.card_empty,pow_zero,Finset.prod_empty,mul_one] at tail
  have card : (E.card:ℝ) ≤ 4*X/lo := calc
    _ ≤ ((∑ p ∈ P, N/(p*p):ℕ):ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun p _ => (Nat.card_multiples' N (p*p)).le))
    _ ≤ (N:ℝ)*∑ p ∈ P, 1/(p:ℝ)^2 := by
      push_cast; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ => ?_
      simpa only [Nat.cast_mul,pow_two,mul_one_div] using (Nat.cast_div_le (m := N) (n := p*p) (α := ℝ))
    _ ≤ (2*X)*(2/lo) := mul_le_mul (Nat.floor_le (by positivity)) tail (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    _ = _ := by ring
  have mass : (∑ n ∈ S, ‖repeatedCoeff lo hi B f n‖^2/(n:ℝ)^2)≤16/(X*lo) := calc
    _ ≤ ∑ n ∈ S, if n∈E then 4/X^2 else 0 := by
      refine Finset.sum_le_sum fun n hn => ?_
      split_ifs with h
      · apply div_le_div₀ (by norm_num) _ (by positivity) (pow_le_pow_left₀ xp.le (ir hn).1 2)
        exact (pow_le_pow_left₀ (norm_nonneg _) (repeated_bound X lo hi xp hip B f hf hn) 2).trans_eq (by norm_num)
      · have zero : repeatedCoeff lo hi B f n=0 := by
          apply squareRemainder_eq_zero
          intro p hp dv; apply h
          exact Finset.mem_biUnion.mpr ⟨p,hp,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp (sub hn)).2),(Nat.cast_pos.mp (xp.trans_le (ir hn).1)).ne',dv⟩⟩
        simp [zero]
    _ ≤ (E.card:ℝ)*(4/X^2) := by
      rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]; gcongr; exact fun n h => (Finset.mem_filter.mp h).2
    _ ≤ _ := (mul_le_mul_of_nonneg_right card (by positivity : 0≤4/X^2)).trans_eq (by field_simp; norm_num)
  have front : T-(-T)+K*(N:ℝ)≤2*T+2*K*X := by linarith [mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity : 0≤2*X)) kp.le]
  apply (M S _ _ sub _ _ (by linarith : -T≤T)).trans
  apply (mul_le_mul front mass (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)).trans
  field_simp; nlinarith [mul_nonneg kp.le tp]
end MR2016

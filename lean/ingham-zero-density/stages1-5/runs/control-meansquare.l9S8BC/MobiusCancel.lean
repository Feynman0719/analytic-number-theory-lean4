import Mathlib
noncomputable section
set_option autoImplicit false
open Finset ArithmeticFunction
namespace Ingham

private def copMu (g d : ℕ) : ℝ := if g.Coprime d then (moebius d:ℝ) else 0

private theorem copMu_abs (g d : ℕ) : |copMu g d| ≤ 1 := by
  unfold copMu; split_ifs
  · rw [← Int.cast_abs]; exact_mod_cast abs_moebius_le_one
  · norm_num

private theorem divisor_cancellation (g : ℕ) {n : ℕ} (hn : 0<n) :
    |∑ d ∈ n.divisors, copMu g d| ≤ 1 := by
  let S := n.divisors.filter g.Coprime
  let P := ∏ d ∈ S, d
  let m := n.gcd P
  have hP : g.Coprime P := Nat.coprime_prod_right_iff.mpr fun d hd => (mem_filter.mp hd).2
  have hm : 0 < m := Nat.gcd_pos_of_pos_left P hn
  have eq : S = m.divisors := by
    ext d
    constructor
    · intro hd
      exact Nat.mem_divisors.mpr ⟨Nat.dvd_gcd (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1)
        (Finset.dvd_prod_of_mem id hd),hm.ne'⟩
    · intro hd
      have dvd := Nat.dvd_of_mem_divisors hd
      exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd.trans (Nat.gcd_dvd_left ..),hn.ne'⟩,
        hP.coprime_dvd_right (dvd.trans (Nat.gcd_dvd_right ..))⟩
  simp only [copMu,← Finset.sum_filter]
  change |∑ d ∈ S, (moebius d:ℝ)| ≤ 1
  rw [eq,← Int.cast_sum,← Int.cast_abs]
  have hh : (∑ d ∈ m.divisors, moebius d) = if m=1 then 1 else 0 := by
    rw [← coe_mul_zeta_apply,moebius_mul_coe_zeta,ArithmeticFunction.one_apply]
  rw [hh]; split_ifs <;> norm_num

private theorem cop_harmonic (g N : ℕ) : |∑ d ∈ Icc 1 N, copMu g d / d| ≤ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl|hN
  · simp
  have hNr : 0 < (N:ℝ) := by exact_mod_cast hN
  let S := Icc 1 N
  have floorbound : |∑ d ∈ S, copMu g d * ((N/d:ℕ):ℝ)| ≤ N := by
    have rep (d : ℕ) : copMu g d * ((N/d:ℕ):ℝ) =
        ∑ _x ∈ (Ioc 0 N).filter (fun x => d ∣ x), copMu g d := by
      rw [sum_const,← Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul,mul_comm]
    simp_rw [rep]
    rw [Finset.sum_comm' (t' := Ioc 0 N) (s' := fun x => S.filter (· ∣ x)) (by simp [S]; tauto)]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ _x ∈ Ioc 0 N, (1:ℝ) := by
        apply sum_le_sum
        intro n hn
        have h := mem_Ioc.mp hn
        have eq : S.filter (· ∣ n) = n.divisors := by
          ext d; simp only [S,mem_filter,mem_Icc,Nat.mem_divisors]; constructor
          · exact fun hd => ⟨hd.2,h.1.ne'⟩
          · exact fun hd => ⟨⟨Nat.pos_of_dvd_of_pos hd.1 h.1,(Nat.le_of_dvd h.1 hd.1).trans h.2⟩,hd.1⟩
        rw [eq]; exact divisor_cancellation g h.1
      _ = _ := by simp
  have err (d : ℕ) (hd : d ∈ S) : |copMu g d*((N:ℝ)/d-((N/d:ℕ):ℝ))| ≤ 1 := by
    have hd0 := (mem_Icc.mp hd).1
    have hpos : 0 < (d:ℝ) := by exact_mod_cast hd0
    have eq : (N:ℝ)/d-((N/d:ℕ):ℝ) = (N%d:ℕ)/ (d:ℝ) := by
      have hn : (↑(N%d) : ℝ) + d*↑(N/d:ℕ) = N := by exact_mod_cast Nat.mod_add_div N d
      field_simp; linarith
    rw [eq,abs_mul,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le)]
    apply (mul_le_of_le_one_left (by positivity) (copMu_abs g d)).trans
    exact (div_le_one hpos).mpr (by exact_mod_cast (Nat.mod_lt N hd0).le)
  have C : (N:ℝ)*(∑ d ∈ S, copMu g d/d) =
      (∑ d ∈ S, copMu g d * ((N/d:ℕ):ℝ)) + ∑ d ∈ S, copMu g d * ((N:ℝ)/d-((N/d:ℕ):ℝ)) := by
    rw [mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro d _; ring
  have last : |∑ d ∈ S, copMu g d * ((N:ℝ)/d-((N/d:ℕ):ℝ))| ≤ N := by
    apply (abs_sum_le_sum_abs _ _).trans
    exact (sum_le_sum err).trans_eq (by simp [S])
  have ht := congrArg abs C
  rw [abs_mul,abs_of_pos hNr] at ht
  change |∑ d ∈ S, copMu g d/d| ≤ 2
  nlinarith [abs_add_le (∑ d ∈ S, copMu g d * ((N/d:ℕ):ℝ)) (∑ d ∈ S, copMu g d*((N:ℝ)/d-((N/d:ℕ):ℝ)))]

/-- Elementary uniform bound for the coprime-restricted Möbius Dirichlet polynomial
on the real axis. It suffices for the logarithmic order of Ramaré's Lemma 5.5. -/
theorem coprime_moebius_weight (g N : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    |∑ d ∈ Icc 1 N, (if g.Coprime d then (moebius d:ℝ) else 0)*(d:ℝ)^(-u)| ≤ 2 := by
  let f (j : ℕ) : ℝ := (j+1:ℝ)^(1-u)
  let A (j : ℕ) : ℝ := ∑ d ∈ Icc 1 j, copMu g d / d
  have bound (j : ℕ) : |A j| ≤ 2 := cop_harmonic _ _
  have pos (j : ℕ) : 0 ≤ f j := by dsimp [f]; positivity
  have dec (j : ℕ) : f (j+1) ≤ f j := Real.rpow_le_rpow_of_nonpos (by positivity) (by push_cast; linarith) (by linarith)
  let b (d : ℕ) := copMu g d * (d:ℝ)^(-u)
  have identity (j : ℕ) : ∑ d ∈ Icc 1 j, b d =
      A j*f j + ∑ k ∈ range j, A (k+1)*(f k - f (k+1)) := by
    induction j with
    | zero => simp [A]
    | succ j ih =>
      have stepA : A (j+1) = A j + copMu g (j+1)/(j+1) := by simp [A,sum_Icc_succ_top]
      have factor : b (j+1) = (copMu g (j+1)/(j+1))*f j := by
        dsimp [b,f]
        push_cast
        rw [show 1-u = 1+(-u) by ring,Real.rpow_add (by positivity), Real.rpow_one]
        field_simp
      rw [sum_Icc_succ_top (by omega),ih,sum_range_succ,factor,stepA]; ring
  change |∑ d ∈ Icc 1 N, b d| ≤ _
  rw [identity]
  apply (abs_add_le ..).trans
  calc
    _ ≤ 2*f N + ∑ k ∈ range N, 2*(f k-f (k+1)) := by
      apply add_le_add
      · rw [abs_mul,abs_of_nonneg (pos _)]; gcongr; exact bound _
      · apply (abs_sum_le_sum_abs _ _).trans
        apply sum_le_sum; intro k _
        rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr (dec _))]; exact mul_le_mul_of_nonneg_right (bound _) (sub_nonneg.mpr (dec _))
    _ = 2 := by
      rw [← mul_sum, Finset.sum_range_sub' f N]; simp [f]; ring

#print axioms copMu
#print axioms copMu_abs
#print axioms divisor_cancellation
#print axioms cop_harmonic
end Ingham

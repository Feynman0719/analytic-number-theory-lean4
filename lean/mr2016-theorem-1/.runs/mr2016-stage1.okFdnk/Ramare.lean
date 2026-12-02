import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

set_option autoImplicit false

namespace MR2016

/-- Distinct divisors drawn from a finite block of primes. -/
def blockDivisors (P : Finset ℕ) (n : ℕ) : Finset ℕ := P.filter (· ∣ n)

private theorem blockDivisors_mul (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q)
    {p m : ℕ} (hp : p ∈ P) :
    blockDivisors P (p * m) = insert p (blockDivisors P m) := by
  ext q
  simp only [blockDivisors, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hq, hd⟩
    rcases (hP q hq).dvd_mul.mp hd with hd | hd
    · exact Or.inl ((Nat.dvd_prime (hP p hp)).mp hd |>.resolve_left (hP q hq).ne_one)
    · exact Or.inr ⟨hq, hd⟩
  · rintro (rfl | ⟨hq, hd⟩)
    · exact ⟨hp, dvd_mul_right _ _⟩
    · exact ⟨hq, dvd_mul_of_dvd_right hd p⟩

/-- The remainder for one incidence n = p*m. Both its coefficient and its
denominator may change when p divides m. -/
noncomputable def squareCorrection (P : Finset ℕ) (a b c : ℕ → ℂ) (p m : ℕ) : ℂ :=
  if p ∣ m then
    a (p * m) / ((blockDivisors P (p * m)).card : ℂ) -
      c p * b m / (((blockDivisors P m).card : ℂ) + 1)
  else 0

private theorem incidence_weight (P : Finset ℕ) (hP : ∀ q ∈ P, Nat.Prime q)
    (a b c : ℕ → ℂ) (hmul : ∀ p ∈ P, ∀ m, ¬p ∣ m → a (p*m) = c p * b m)
    {p : ℕ} (hp : p ∈ P) (m : ℕ) :
    a (p*m) / ((blockDivisors P (p*m)).card : ℂ) =
      c p * b m / (((blockDivisors P m).card : ℂ) + 1) +
        squareCorrection P a b c p m := by
  by_cases hd : p ∣ m
  · simp [squareCorrection, hd]
  · have hn : p ∉ blockDivisors P m := by simp [blockDivisors, hd]
    rw [blockDivisors_mul P hP hp, Finset.card_insert_of_notMem hn, hmul p hp m hd]
    simp [squareCorrection, hd]

/-- Exact weighted Ramaré decomposition on any finite window. The outer
sum of the main contribution runs over the primes; n/p is the cofactor. -/
theorem ramare_window (P S : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (a b c w : ℕ → ℂ) (hmul : ∀ p ∈ P, ∀ m, ¬p ∣ m → a (p*m) = c p * b m) :
    ∑ n ∈ S, w n * a n =
      (∑ n ∈ S.filter (fun n => (blockDivisors P n).card = 0), w n * a n) +
      (∑ p ∈ P, ∑ n ∈ S.filter (fun n => p ∣ n),
        w n * (c p * b (n/p) / (((blockDivisors P (n/p)).card : ℂ) + 1))) +
      ∑ p ∈ P, ∑ n ∈ S.filter (fun n => p ∣ n),
        w n * squareCorrection P a b c p (n/p) := by
  classical
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm (s := P) (t := S), Finset.sum_comm (s := P) (t := S)]
  simp only [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  by_cases hz : (blockDivisors P n).card = 0
  · have hnone : ∀ p ∈ P, ¬p ∣ n := by
      intro p hp hd
      have hm : p ∈ blockDivisors P n := Finset.mem_filter.mpr ⟨hp, hd⟩
      exact (Finset.card_ne_zero_of_mem hm) hz
    simp [hz, Finset.sum_eq_zero fun p hp => ite_eq_right (hnone p hp)]
  · rw [ite_eq_right hz, zero_add, ← Finset.sum_add_distrib]
    calc
      w n * a n = ∑ p ∈ blockDivisors P n, w n * (a n / ((blockDivisors P n).card : ℂ)) := by
        simp [nsmul_eq_mul]
        field_simp
      _ = _ := by
        change (∑ p ∈ P.filter (· ∣ n), _) = _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro p hp
        by_cases hd : p ∣ n
        · simp only [ite_eq_left hd, ← mul_add]
          have he := incidence_weight P hP a b c hmul hp (n/p)
          rw [Nat.mul_div_cancel' hd] at he
          rw [he]
        · simp [hd]

/-- The combined coefficient lost to repeated primes. -/
noncomputable def squareRemainder (P : Finset ℕ) (a b c : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ p ∈ blockDivisors P n, squareCorrection P a b c p (n/p)

theorem correction_sum_eq (P S : Finset ℕ) (a b c w : ℕ → ℂ) :
    (∑ p ∈ P, ∑ n ∈ S.filter (fun n => p ∣ n),
      w n * squareCorrection P a b c p (n/p)) =
    ∑ n ∈ S, w n * squareRemainder P a b c n := by
  classical
  simp only [Finset.sum_filter, squareRemainder, blockDivisors, Finset.mul_sum,
    mul_ite, mul_zero]
  exact Finset.sum_comm

theorem squareRemainder_eq_zero (P : Finset ℕ) (a b c : ℕ → ℂ) (n : ℕ)
    (hfree : ∀ p ∈ P, ¬p*p ∣ n) : squareRemainder P a b c n = 0 := by
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨hpP, hpn⟩ := Finset.mem_filter.mp hp
  have h : ¬p ∣ n/p := fun hd => hfree p hpP ((Nat.dvd_div_iff_mul_dvd hpn).mp hd)
  simp [squareCorrection, h]

private theorem norm_incidence_error (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (a b c : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    (hc : ∀ p ∈ P, ‖c p‖ ≤ 1) {p : ℕ} (hp : p ∈ P) (m : ℕ) :
    ‖squareCorrection P a b c p m‖ ≤ 2 / ((blockDivisors P (p*m)).card : ℝ) := by
  by_cases hd : p ∣ m
  · have hm : p ∈ blockDivisors P m := Finset.mem_filter.mpr ⟨hp, hd⟩
    have he : blockDivisors P (p*m) = blockDivisors P m := by
      rw [blockDivisors_mul P hP hp, Finset.insert_eq_of_mem hm]
    let d := (blockDivisors P m).card
    have hdpos : 0 < (d : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨p,hm⟩
    rw [squareCorrection, ite_eq_left hd, he]
    apply (norm_sub_le _ _).trans
    change ‖a (p*m) / (d : ℂ)‖ + ‖c p * b m / ((d : ℂ) + 1)‖ ≤ 2 / (d : ℝ)
    rw [norm_div, norm_div, norm_mul, ← Nat.cast_succ, Complex.norm_natCast, Complex.norm_natCast,
      Nat.cast_succ]
    have hprod : ‖c p‖ * ‖b m‖ ≤ 1 := by
      simpa using mul_le_mul (hc p hp) (hb m) (norm_nonneg _) zero_le_one
    have hfirst := div_le_div_of_nonneg_right (ha (p*m)) hdpos.le
    have hsecond : ‖c p‖ * ‖b m‖ / ((d : ℝ) + 1) ≤ 1 / (d : ℝ) :=
      (div_le_div_of_nonneg_right hprod (by positivity)).trans
        (one_div_le_one_div_of_le hdpos (by linarith))
    exact (add_le_add hfirst hsecond).trans_eq (by ring)
  · simp only [squareCorrection, ite_eq_right hd, norm_zero]
    positivity

/-- Uniform pointwise bound, including n with many repeated block primes. -/
theorem norm_squareRemainder_le (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p)
    (a b c : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) (hb : ∀ m, ‖b m‖ ≤ 1)
    (hc : ∀ p ∈ P, ‖c p‖ ≤ 1) (n : ℕ) : ‖squareRemainder P a b c n‖ ≤ 2 := by
  by_cases hz : (blockDivisors P n).card = 0
  · simp [squareRemainder, Finset.card_eq_zero.mp hz]
  · calc
      _ ≤ ∑ p ∈ blockDivisors P n, ‖squareCorrection P a b c p (n/p)‖ :=
        norm_sum_le _ _
      _ ≤ ∑ _p ∈ blockDivisors P n, 2 / ((blockDivisors P n).card : ℝ) := by
        apply Finset.sum_le_sum
        intro p hp
        obtain ⟨hpP, hpn⟩ := Finset.mem_filter.mp hp
        have h := norm_incidence_error P hP a b c ha hb hc hpP (n/p)
        rwa [Nat.mul_div_cancel' hpn] at h
      _ = 2 := by simp [nsmul_eq_mul, hz, mul_div_cancel₀]

#print axioms ramare_window
#print axioms norm_squareRemainder_le

end MR2016

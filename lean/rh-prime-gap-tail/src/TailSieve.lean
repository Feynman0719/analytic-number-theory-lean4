import TailArithmetic
namespace PrimeTail
def coverTest (D b : ℕ) (p : ℕ) : List ℕ → Bool
  | [] => decide (b < p)
  | q :: qs => decide (p < q ∧ q ≤ p+D ∧ Nat.Prime q) && coverTest D b q qs

theorem cover_sound {D b p : ℕ} (cs : List ℕ) (h : coverTest D b p cs = true)
    {k : ℕ} (hk : p ≤ k) (hb : k ≤ b) : ∃ q, Nat.Prime q ∧ k < q ∧ q ≤ k+D := by
  induction cs generalizing p with
  | nil => simp [coverTest] at h; omega
  | cons q cs ih =>
    simp only [coverTest,Bool.and_eq_true,decide_eq_true_eq] at h
    by_cases hh : k < q
    · exact ⟨q,h.1.2.2,hh,by omega⟩
    · exact ih h.2 (by omega)

theorem cover_gap {D b : ℕ} {cs : List ℕ} (hc : coverTest D b 2 cs = true)
    (n : ℕ) (hb : primeAt n ≤ b) : gap n ≤ D := by
  have hprime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  obtain ⟨q,hq,hk,hu⟩ := cover_sound cs hc hprime.two_le hb
  have hn : primeAt (n+1) ≤ q := by
    by_contra! hh
    exact (Nat.not_lt_of_ge (Nat.le_nth_of_lt_nth_succ hh hq)) hk
  unfold gap
  have : (primeAt (n+1) : ℝ) ≤ (primeAt n : ℝ)+D := by exact_mod_cast hn.trans hu
  linarith
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000
def cover5 : List ℕ := [3, 5, 7]
theorem sieve5 : coverTest 2 5 2 cover5 = true := by decide +kernel
def cover16 : List ℕ := [5, 7, 11, 13, 17]
theorem sieve16 : coverTest 4 16 2 cover16 = true := by decide +kernel
def cover64 : List ℕ := [7, 13, 19, 23, 31, 37, 43, 47, 53, 61, 67]
theorem sieve64 : coverTest 8 64 2 cover64 = true := by decide +kernel
theorem cover_gap_from {D b p : ℕ} {cs : List ℕ} (hc : coverTest D b p cs = true)
    (n : ℕ) (hp : p ≤ primeAt n) (hb : primeAt n ≤ b) : gap n ≤ D := by
  obtain ⟨q,hq,hk,hu⟩ := cover_sound cs hc hp hb
  have hn : primeAt (n+1) ≤ q := by
    by_contra! hh
    exact (Nat.not_lt_of_ge (Nat.le_nth_of_lt_nth_succ hh hq)) hk
  unfold gap
  have : (primeAt (n+1) : ℝ) ≤ (primeAt n : ℝ)+D := by exact_mod_cast hn.trans hu
  linarith
end PrimeTail

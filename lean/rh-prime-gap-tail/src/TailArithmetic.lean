import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

open Finset Real
noncomputable section
namespace PrimeTail

def primeAt (n : ℕ) : ℕ := Nat.nth Nat.Prime n
def gap (n : ℕ) : ℝ := (primeAt (n+1) : ℝ) - primeAt n

theorem gap_nonneg (n : ℕ) : 0 ≤ gap n := by
  apply sub_nonneg.mpr
  exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.le_succ n)

def indices (x N : ℝ) : Finset ℕ :=
  (range (⌊2*x⌋₊+1)).filter (fun n => x ≤ primeAt n ∧ (primeAt n : ℝ) ≤ 2*x ∧ N ≤ gap n)

def tail (x N : ℝ) := ∑ n ∈ indices x N, gap n

theorem mem_indices {x N : ℝ} {n : ℕ} :
    n ∈ indices x N ↔ x ≤ primeAt n ∧ (primeAt n : ℝ) ≤ 2*x ∧ N ≤ gap n := by
  simp only [indices,mem_filter,mem_range]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  exact Nat.lt_succ_of_le ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).id_le n |>.trans
    (Nat.le_floor h.2.1))

theorem tail_le_span {x N D : ℝ} (hx : 0 ≤ x) (hD : 0 ≤ D)
    (h : ∀ n ∈ indices x N, gap n ≤ D) : tail x N ≤ x+D := by
  classical
  let s := indices x N
  change ∑ i ∈ s, gap i ≤ _
  by_cases hn : s.Nonempty
  · let a := s.min' hn
    let b := s.max' hn
    have ha : a ∈ s := min'_mem _ _
    have hb : b ∈ s := max'_mem _ _
    have hab : a ≤ b := min'_le _ _ hb
    have hh : ∑ i ∈ s, gap i ≤ ∑ i ∈ Ico a (b+1), gap i :=
      sum_le_sum_of_subset_of_nonneg (fun i hi => mem_Ico.mpr
        ⟨min'_le _ _ hi,Nat.lt_succ_of_le (le_max' _ _ hi)⟩) (fun i _ _ => gap_nonneg i)
    rw [sum_Ico_eq_sub _ (Nat.le_succ_of_le hab)] at hh
    have tel (k : ℕ) : ∑ i ∈ range k, gap i = (primeAt k : ℝ) - primeAt 0 := by
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ,ih]; unfold gap; ring
    rw [tel,tel] at hh
    have h1 := (mem_indices.mp ha).1
    have h2 := (mem_indices.mp hb).2.1
    have h3 := h b hb
    unfold gap at h3
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hn]
    simpa using add_nonneg hx hD

theorem tail_times_threshold {x N D : ℝ} (hx : 0 ≤ x) (_hN : 0 < N) (hD : 0 ≤ D)
    (hd : ∀ n ∈ indices x N, gap n ≤ D) : N * tail x N ≤ D*(x+D) := by
  by_cases h : (indices x N).Nonempty
  · obtain ⟨n,hn⟩ := h
    exact mul_le_mul (le_trans (mem_indices.mp hn).2.2 (hd n hn))
      (tail_le_span hx hD hd) (sum_nonneg fun i _ => gap_nonneg i) hD
  · simp [tail,not_nonempty_iff_eq_empty.mp h,mul_nonneg hD (add_nonneg hx hD)]

def Table1476 : Prop := ∀ x : ℝ, 10000 ≤ x → x ≤ 10^18 →
  ∀ n, x ≤ primeAt n → (primeAt n : ℝ) ≤ 2*x → gap n ≤ 1476

theorem medium_tail (table : Table1476) {x N : ℝ} (hx : 10000 ≤ x) (hu : x ≤ 10^18)
    (hN : 0 < N) : tail x N < 24*x*(log x)^2/N := by
  have h13 := Real.log_le_log (by positivity : (0:ℝ) < 2^13) (show (2:ℝ)^13 ≤ x by linarith)
  rw [Real.log_pow] at h13
  norm_num at h13
  have hlog : 9 ≤ log x := by linarith [Real.log_two_gt_d9]
  have hd := tail_times_threshold (by linarith : 0 ≤ x) hN (by norm_num : (0:ℝ) ≤ 1476)
    (fun n hn => table x hx hu n (mem_indices.mp hn).1 (mem_indices.mp hn).2.1)
  apply (lt_div_iff₀ hN).mpr
  have hl : 81 ≤ (log x)^2 := by nlinarith [sq_nonneg (log x-9)]
  nlinarith [mul_nonneg (by linarith : 0 ≤ x) (sub_nonneg.mpr hl)]

end PrimeTail

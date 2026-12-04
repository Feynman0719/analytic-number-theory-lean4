import Tail20000
open Real
namespace PrimeTail
theorem small_tail {x N : ℝ} (hx : 2 ≤ x) (hu : x ≤ 10000) (hN : 0 < N) :
    tail x N < 24*x*(log x)^2/N := by
  have hx0 : 0 ≤ x := by linarith
  have base := (Real.log_le_log (by norm_num : (0:ℝ)<2) hx)
  have hlog : 2/3 ≤ log x := by linarith [Real.log_two_gt_d9]
  have calcBound (D : ℕ) (l a : ℝ) (ha : a ≤ x) (hl : l ≤ log x)
      (hl0 : 0 ≤ l) (hc : (D:ℝ) < 24*l^2)
      (hm : (D:ℝ)^2 < a*(24*l^2-D))
      (hd : ∀ n ∈ indices x N, gap n ≤ D) : tail x N < 24*x*(log x)^2/N := by
    have hh := tail_times_threshold hx0 hN (Nat.cast_nonneg D) hd
    have hm' := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hc.le)
    have hs := mul_self_le_mul_self hl0 hl
    apply (lt_div_iff₀ hN).mpr
    nlinarith [mul_nonneg hx0 (sub_nonneg.mpr hs)]
  by_cases h3 : x < 3
  · apply calcBound 2 (2/3) 2 hx hlog (by norm_num) (by norm_num) (by norm_num)
    intro n hn
    apply cover_gap sieve5
    have h := (mem_indices.mp hn).2.1
    have h' : (primeAt n : ℝ) < 6 := by linarith
    exact Nat.le_of_lt_succ (by exact_mod_cast h')
  by_cases h8 : x ≤ 8
  · apply calcBound 4 (2/3) 3 (by linarith) hlog (by norm_num) (by norm_num) (by norm_num)
    intro n hn
    apply cover_gap sieve16
    exact_mod_cast (show (primeAt n : ℝ) ≤ 16 by linarith [(mem_indices.mp hn).2.1])
  by_cases h32 : x ≤ 32
  · have hv := Real.log_le_log (by norm_num : (0:ℝ)<2^3) (show (2:ℝ)^3 ≤ x by linarith)
    rw [Real.log_pow] at hv
    norm_num at hv
    apply calcBound 8 2 8 (by linarith) (by linarith [Real.log_two_gt_d9])
      (by norm_num) (by norm_num) (by norm_num)
    intro n hn
    apply cover_gap sieve64
    exact_mod_cast (show (primeAt n : ℝ) ≤ 64 by linarith [(mem_indices.mp hn).2.1])
  have hv := Real.log_le_log (by norm_num : (0:ℝ)<2^5) (show (2:ℝ)^5 ≤ x by linarith)
  rw [Real.log_pow] at hv
  norm_num at hv
  apply calcBound 52 3 32 (by linarith) (by linarith [Real.log_two_gt_d9])
    (by norm_num) (by norm_num) (by norm_num)
  intro n hn
  apply gap20000
  exact_mod_cast (show (primeAt n : ℝ) ≤ 20000 by linarith [(mem_indices.mp hn).2.1])
end PrimeTail

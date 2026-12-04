import Chirp
open Real Finset Set
noncomputable section
namespace SplineGap.Dual
theorem lastNode (L n : ℕ) (hn : 0<n) (w : ℕ → ℝ) : node L n w n=0 := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  unfold node
  have e (k : ℕ) : π*oddMode k*n/(2*n)=π/2+(k:ℤ)*π := by
    unfold oddMode
    push_cast; field_simp; ring
  simp_rw [e,cos_add_int_mul_pi,cos_pi_div_two,mul_zero]
  simp
theorem neighboringNodes {L n : ℕ} (hn : 0<n) (w : ℕ → ℝ) {q : ℝ} (hq : 0<q)
    (single : ∀ k<n, S (((k-1:ℕ):ℝ)/(2*n))*|node L n w k| < q) :
    ∀ j<n, S ((j:ℝ)/(2*n))*max |node L n w j| |node L n w (j+1)| < q := by
  have hn' : (0:ℝ)<n := by exact_mod_cast hn
  intro j hj
  have hl : ((j-1:ℕ):ℝ)/(2*n) ≤ (j:ℝ)/(2*n) :=
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) (by positivity)
  have hr : (j:ℝ)/(2*n) ≤ 1/2 := by
    apply (div_le_iff₀ (by positivity)).2
    have jn : (j:ℝ) ≤ n := by exact_mod_cast hj.le
    linarith
  have hs := S_antitone ⟨by positivity,hl.trans hr⟩ ⟨by positivity,hr⟩ hl
  rcases le_total |node L n w (j+1)| |node L n w j| with he|he
  · rw [max_eq_left he]
    exact (mul_le_mul_of_nonneg_right hs (abs_nonneg _)).trans_lt (single j hj)
  · rw [max_eq_right he]
    rcases lt_or_eq_of_le (show j+1≤n by omega) with h|h
    · simpa using single (j+1) h
    · rw [h,lastNode L n hn w,abs_zero,mul_zero]; exact hq
end SplineGap.Dual

import JensenCount
noncomputable section
set_option autoImplicit false
open Real Set Ingham
namespace InghamFinish

/-- Jensen on overlapping fixed-radius disks. Each zero is assigned to exactly
one unit height interval, retaining its analytic order. -/
theorem total_count : ∃ G : ℝ, 0<G ∧ ∀ σ T : ℝ, 1/2≤σ → 2≤T →
    (zeroCount σ T:ℝ)≤G*T*log T := by
  classical
  let B := (log 400/log 2+2)/log (14/13)
  have l2 : 0<log 2 := log_pos (by norm_num)
  have l4 : 0<log 400 := log_pos (by norm_num)
  have lR : 0<log (14/13) := log_pos (by norm_num)
  have bp : 0<B := by unfold B;positivity
  refine ⟨2*B,by positivity,?_⟩
  intro σ T hσ ht
  have tp : 0<T := by linarith
  have lt' := log_le_log (by norm_num : (0:ℝ)<2) ht
  have lpos : 0<log T := l2.trans_le lt'
  apply (zeroCount_le_iff ..).mpr
  intro S hS
  let level (z : ℂ) := ⌊z.im⌋₊
  let levels := Finset.range (⌊T⌋₊+1)
  have maps (z : ℂ) (hz : z∈S) : level z∈levels :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono (hS z hz).2.2.2))
  have block (n : ℕ) (hn : n∈levels) :
      (∑ z ∈ S with level z=n,(analyticOrderNatAt riemannZeta z:ℝ))≤B*log T := by
    have fn : n≤⌊T⌋₊ := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    have nt : (n:ℝ)≤T := (Nat.cast_le.mpr fn).trans (Nat.floor_le tp.le)
    apply (disk_estimate ht n nt _ ?_).trans
    · rw [log_mul (by norm_num) (by positivity),Real.log_pow]
      dsimp [B]
      rw [div_mul_eq_mul_div,div_le_div_iff_of_pos_right lR]
      have q := mul_le_mul_of_nonneg_left lt' (div_nonneg l4.le l2.le)
      rw [div_mul_cancel₀ _ l2.ne'] at q
      linarith
    · intro z hz
      obtain ⟨hz,hnz⟩ := Finset.mem_filter.mp hz
      obtain ⟨zero,hx,hy,_⟩ := hS z hz
      have xmax : z.re<1 := lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h zero
      rw [← hnz]
      exact ⟨disk_cover (hσ.trans hx) xmax.le (Nat.floor_le hy.le) (Nat.lt_floor_add_one z.im).le,
        fun eq => by have := congrArg Complex.im eq; simp at this; linarith⟩
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply (Finset.sum_le_sum block).trans
  dsimp only [levels]
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add_one]
  have nf := Nat.floor_le tp.le
  nlinarith only [mul_le_mul_of_nonneg_right (show (⌊T⌋₊:ℝ)+1≤2*T by linarith)
    (mul_pos bp lpos).le]
end InghamFinish

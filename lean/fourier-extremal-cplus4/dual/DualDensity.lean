import Signed
open MeasureTheory Real Set
noncomputable section
namespace SplineGap.Dual
theorem densityCells {L n : ℕ} [NeZero (2*n)] (hL : 0<L) (hLn : L≤n)
    (w : ℕ → ℝ) (plateau : ∀ k<L,w k=1) :
    stepFunction L (fiberCoeff (2*n) (base n w)) =ᵐ[volume] spectrum L n w := by
  have hl : (0:ℝ)<L := by exact_mod_cast hL
  have he (j : ℤ) : ∀ᵐ t : ℝ ∂volume, t≠(j:ℝ)/L := by
    simpa only [ae_iff,not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := volume) ((j:ℝ)/L))
  filter_upwards [ae_all_iff.mpr he] with t ht
  let y := (L:ℝ)*t
  have hn (j : ℤ) : y≠j := by
    intro e
    exact ht j ((eq_div_iff hl.ne').mpr (by simpa [y,mul_comm] using e))
  have hfloor := Int.floor_le y
  have hu := Int.lt_floor_add_one y
  have hlo : (⌊y⌋:ℝ)<y := lt_of_le_of_ne hfloor (Ne.symm (hn _))
  have hab : (L:ℝ)*|t|=|y| := by simp [y,abs_mul,abs_of_pos hl]
  have hk : indexZ ⌊y⌋ = ⌊|y|⌋₊ := by
    by_cases h : 0≤y
    · have z := Int.floor_nonneg.mpr h
      simp [indexZ,z,abs_of_nonneg h,Int.floor_toNat]
    · have z : ¬0≤⌊y⌋ := fun e => h (le_trans (by exact_mod_cast e : (0:ℝ)≤⌊y⌋) hfloor)
      have hh : ⌊-y⌋ = -1-⌊y⌋ := Int.floor_eq_iff.mpr (by push_cast; constructor <;> linarith)
      rw [indexZ,ite_eq_right z,abs_of_neg (lt_of_not_ge h),←hh,Int.floor_toNat]
  change fiberCoeff _ _ ⌊y⌋ = _
  rw [signedReplica,hk,spectrum,hab]
  split_ifs with h
  · have hlt : |y|<(L:ℝ) := by
      have hb : |y|≤(L:ℝ) := by rw [←hab]; nlinarith [mul_le_mul_of_nonneg_left h hl.le]
      apply lt_of_le_of_ne hb
      intro e
      rcases le_or_gt 0 y with hy|hy
      · exact hn (L:ℤ) (by simpa [abs_of_nonneg hy] using e)
      · exact hn (-(L:ℤ)) (by rw [abs_of_neg hy] at e; push_cast; linarith)
    have kl : ⌊|y|⌋₊ < L := (Nat.floor_lt (abs_nonneg _)).mpr hlt
    have kp : principal n ⌊|y|⌋₊ = ⌊|y|⌋₊ := by
      unfold principal
      rw [Nat.mod_eq_of_lt (by omega),min_eq_left (by omega)]
    rw [aliasRatio,kp,plateau _ kl,div_self (by unfold oddMode; positivity)]
    norm_num
  · rfl
end SplineGap.Dual

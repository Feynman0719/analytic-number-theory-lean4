module

public import W10DualFullCos
public import W10RGrid20Centers
public import W10RGrid24Centers

@[expose] public section

namespace W10DualRealBounds

open W10DualFixedPoint

/-- General interpretation of a stored half-array whose entries are checked
against the recurrence. The cosine is evaluated at the original, unrestricted index. -/
theorem stored_cos_error (n m : ℕ) (hn : 0 < n) (centers : Array ℤ)
    (hc : ∀ j, 2 * j ≤ n → centers[j]! = fixedCos n j) :
    |Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) -
       (centers[foldIndex n (m % n)]! : ℝ) / (scale : ℝ)| ≤ 1 / 10^16 := by
  have hj := Nat.mod_lt m hn
  have hfold : 2 * foldIndex n (m % n) ≤ n := by unfold foldIndex; omega
  have hfold' : foldIndex n (foldIndex n (m % n)) = foldIndex n (m % n) := by
    rw [foldIndex, min_eq_left]; omega
  have hfix : fixedCos n (foldIndex n (m % n)) = fixedCos n (m % n) := by
    simp only [fixedCos, hfold']
  rw [hc _ hfold, hfix]
  exact fixedCos_mod n m hn

theorem stored_cos_400 (m : ℕ) :
    |Real.cos (2 * Real.pi * (m : ℝ) / 400) -
       (Grid20.centers[foldIndex 400 (m % 400)]! : ℝ) / (scale : ℝ)| ≤ 1 / 10^16 :=
  stored_cos_error 400 m (by decide) Grid20.centers (fun j hj => Grid20.centers_all j (by omega))

theorem stored_cos_384 (m : ℕ) :
    |Real.cos (2 * Real.pi * (m : ℝ) / 384) -
       (Grid24.centers[foldIndex 384 (m % 384)]! : ℝ) / (scale : ℝ)| ≤ 1 / 10^16 :=
  stored_cos_error 384 m (by decide) Grid24.centers (fun j hj => Grid24.centers_all j (by omega))

/-- Integer-scaled comparison for summing nonnegative certificate weights. -/
theorem stored_cos_half_lower (n j : ℕ) (hn : 0 < n) (hj : 2 * j ≤ n)
    (c : ℤ) (hc : c = fixedCos n j) :
    (c : ℝ) - (err : ℝ) ≤ (scale : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) := by
  have h := fixedCos_half n j hn hj
  rw [← hc] at h
  have hb := (abs_le.mp h).1
  have hs : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]
  have he : 1 / (10 : ℝ)^16 = (err : ℝ) / (scale : ℝ) := by norm_num [err,scale]
  have h' : ((c : ℝ) - (err : ℝ)) / (scale : ℝ) ≤ Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) := by
    rw [sub_div]
    rw [he] at hb
    linarith only [hb]
  simpa only [mul_comm (scale : ℝ)] using (div_le_iff₀ hs).mp h'

theorem stored_half_lower_400 (j : ℕ) (hj : 2 * j ≤ 400) :
    (Grid20.centers[j]! : ℝ) - (err : ℝ) ≤ (scale : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / 400) :=
  stored_cos_half_lower 400 j (by decide) hj _ (Grid20.centers_all j (by omega))

theorem stored_half_lower_384 (j : ℕ) (hj : 2 * j ≤ 384) :
    (Grid24.centers[j]! : ℝ) - (err : ℝ) ≤ (scale : ℝ) * Real.cos (2 * Real.pi * (j : ℝ) / 384) :=
  stored_cos_half_lower 384 j (by decide) hj _ (Grid24.centers_all j (by omega))

end W10DualRealBounds

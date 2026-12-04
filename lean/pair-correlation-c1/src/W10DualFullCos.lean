module

public import W10DualPointwise

@[expose] public section

namespace W10DualRealBounds

open W10DualFixedPoint

/-- Reflection in the period reduces all grid residues to the stored half-period. -/
theorem fixedCos_residue (n j : ℕ) (hn : 0 < n) (hj : j < n) :
    |Real.cos (2 * Real.pi * (j : ℝ) / (n : ℝ)) -
       ((fixedCos n j : ℤ) : ℝ) / (scale : ℝ)| ≤ 1 / 10^16 := by
  by_cases h : 2 * j ≤ n
  · exact fixedCos_half n j hn h
  · have hjn : j ≤ n := hj.le
    have hhalf : 2 * (n - j) ≤ n := by omega
    have hf : foldIndex n j = n - j := by unfold foldIndex; omega
    have hff : foldIndex n (n - j) = n - j := by unfold foldIndex; omega
    have heq : fixedCos n (n - j) = fixedCos n j := by simp only [fixedCos, hff, hf]
    have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have ha : 2 * Real.pi * ((n - j : ℕ) : ℝ) / (n : ℝ) =
        2 * Real.pi - 2 * Real.pi * (j : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hjn]
      field_simp
    have H := fixedCos_half n (n - j) hn hhalf
    rwa [ha, Real.cos_two_pi_sub, heq] at H

/-- The actual angle at any natural index is enclosed by the certificate at
its residue, including products of a Fourier mode and a sample index. -/
theorem fixedCos_mod (n m : ℕ) (hn : 0 < n) :
    |Real.cos (2 * Real.pi * (m : ℝ) / (n : ℝ)) -
       ((fixedCos n (m % n) : ℤ) : ℝ) / (scale : ℝ)| ≤ 1 / 10^16 := by
  have hd : ((m % n : ℕ) : ℝ) + (n : ℝ) * ((m / n : ℕ) : ℝ) = (m : ℝ) := by
    exact_mod_cast Nat.mod_add_div m n
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hangle : 2 * Real.pi * (m : ℝ) / (n : ℝ) =
      (2 * Real.pi * ((m % n : ℕ) : ℝ) / (n : ℝ)) + ((m / n : ℕ) : ℝ) * (2 * Real.pi) := by
    rw [← hd]
    field_simp
  rw [hangle, Real.cos_add_nat_mul_two_pi]
  exact fixedCos_residue n (m % n) hn (Nat.mod_lt _ hn)

theorem fixedCos_400 (m : ℕ) :
    |Real.cos (2 * Real.pi * (m : ℝ) / 400) -
       ((fixedCos 400 (m % 400) : ℤ) : ℝ) / (scale : ℝ)| ≤ 1 / 10^16 :=
  fixedCos_mod 400 m (by decide)

theorem fixedCos_384 (m : ℕ) :
    |Real.cos (2 * Real.pi * (m : ℝ) / 384) -
       ((fixedCos 384 (m % 384) : ℤ) : ℝ) / (scale : ℝ)| ≤ 1 / 10^16 :=
  fixedCos_mod 384 m (by decide)

end W10DualRealBounds

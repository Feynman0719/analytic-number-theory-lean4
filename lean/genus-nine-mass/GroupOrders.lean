import GenusNineMass
namespace GenusNine
open SiegelMass Space
noncomputable section
private theorem standard_step (n : ℕ) :
    ((2*(n+1) : ℕ) : ℚ) / Nat.card (standard (n+1)).aut =
      1 / (Nat.card (standard n).aut : ℚ) := by
  have h := classSum_card_norm_one_eq_mass (fun _ : Unit ↦ standard (n+1))
    (fun _ : Unit ↦ standard n) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ v ↦ by obtain ⟨i,b,rfl⟩ := axis_onto v;exact ⟨(),⟨deleteAxis i b⟩⟩)
    (fun _ ↦ ⟨(),axis 0 false,⟨deleteAxis 0 false⟩⟩)
  simpa only [Fintype.sum_unique,standard_card] using h

theorem standard_aut_card (n : ℕ) : Nat.card (standard n).aut = 2^n * n.factorial := by
  induction n with
  | zero =>
    have : Subsingleton (standard 0).aut := by
      constructor
      intro f g
      apply Subtype.ext
      apply LinearEquiv.ext
      intro x
      exact Subsingleton.elim _ _
    simp [Nat.card_unique]
  | succ n ih =>
    have h := standard_step n
    have a : (Nat.card (standard n).aut : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have b : (Nat.card (standard (n+1)).aut : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    rw [div_eq_div_iff b a,one_mul] at h
    have e : 2*(n+1)*Nat.card (standard n).aut = Nat.card (standard (n+1)).aut := by exact_mod_cast h
    rw [← e,ih,pow_succ,Nat.factorial_succ];ring

theorem mixed_aut_card : Nat.card mixed.aut = 2 * Nat.card E8.aut := by
  have h := genus_nine_mass_identity
  have step := standard_step 8
  have hstd : 18 / (Nat.card (standard 9).aut : ℚ) = 1 / (Nat.card (standard 8).aut : ℚ) := by
    exact step
  rw [hstd] at h
  have eq := add_left_cancel h
  have a : (Nat.card mixed.aut : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have b : (Nat.card E8.aut : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [div_eq_div_iff a b,one_mul] at eq
  exact_mod_cast eq.symm
end
end GenusNine

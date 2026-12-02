import ShiftedFiber
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace Conrey

theorem shift_gcd_dvd (h k : ℕ) (m n : ℤ) :
    (h.gcd k : ℤ) ∣ (h : ℤ) * m - (k : ℤ) * n := by
  have left : (h.gcd k : ℤ) ∣ (h : ℤ) := by exact_mod_cast Nat.gcd_dvd_left h k
  have right : (h.gcd k : ℤ) ∣ (k : ℤ) := by exact_mod_cast Nat.gcd_dvd_right h k
  exact dvd_sub (dvd_mul_of_dvd_left left _) (dvd_mul_of_dvd_left right _)

theorem fiber_empty_of_gcd_not_dvd (h k : ℕ) (S : Finset (ℕ × ℕ)) (Δ : ℤ)
    (bad : ¬ (h.gcd k : ℤ) ∣ Δ) :
    S.filter (fun p ↦ signedShift h k p = Δ) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro p hp
  exact bad ((Finset.mem_filter.mp hp).2 ▸ shift_gcd_dvd h k p.1 p.2)

private theorem congruence (h k : ℕ) (m Δ : ℤ) :
    (∃ n : ℤ, (h : ℤ)*m - (k : ℤ)*n = Δ) ↔ (h : ZMod k) * (m : ZMod k) = (Δ : ZMod k) := by
  have cast_sub : (((h : ℤ)*m - Δ : ℤ) : ZMod k) =
      (h : ZMod k)*(m : ZMod k) - (Δ : ZMod k) := by
    push_cast
    rfl
  rw [← sub_eq_zero, ← cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by linarith⟩

theorem reduced_congruence (h k : ℕ) (_hk : 0 < k) (_cop : h.Coprime k) (m Δ : ℤ) :
    (∃ n : ℤ, (h : ℤ)*m - (k : ℤ)*n = Δ) ↔ (h : ZMod k) * (m : ZMod k) = (Δ : ZMod k) :=
  congruence h k m Δ

theorem inverse_residue_class (h k : ℕ) (hk : 0 < k) (cop : h.Coprime k) (m Δ : ℤ) :
    (∃ n : ℤ, (h : ℤ)*m - (k : ℤ)*n = Δ) ↔
      (m : ZMod k) = (h : ZMod k)⁻¹ * (Δ : ZMod k) := by
  rw [reduced_congruence h k hk cop]
  have unit := (ZMod.isUnit_iff_coprime h k).mpr cop
  constructor
  · intro eqn
    rw [← eqn, ← mul_assoc, ZMod.inv_mul_of_unit _ unit, one_mul]
  · intro eqn
    rw [eqn, ← mul_assoc, ZMod.mul_inv_of_unit _ unit, one_mul]

theorem divide_shift_iff (h k : ℕ) (hk : 0 < k) (m n Δ : ℤ)
    (hd : (h.gcd k : ℤ) ∣ Δ) :
    (h : ℤ)*m - (k : ℤ)*n = Δ ↔
      ((h / h.gcd k : ℕ) : ℤ)*m - ((k / h.gcd k : ℕ) : ℤ)*n = Δ / (h.gcd k : ℤ) := by
  let g := h.gcd k
  have hg : 0 < g := Nat.gcd_pos_of_pos_right h hk
  have gz : (g : ℤ) ≠ 0 := by exact_mod_cast hg.ne'
  have H : ((h / g : ℕ) : ℤ) * (g : ℤ) = h := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left h k)
  have K : ((k / g : ℕ) : ℤ) * (g : ℤ) = k := by exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_right h k)
  have D : (Δ / (g : ℤ)) * g = Δ := Int.ediv_mul_cancel hd
  change _ ↔ ((h / g : ℕ) : ℤ)*m - ((k / g : ℕ) : ℤ)*n = Δ / (g : ℤ)
  conv_rhs =>
    rw [← mul_left_inj' gz, sub_mul, mul_right_comm _ m, mul_right_comm _ n, H, K, D]

theorem gcd_reduced_congruence (h k : ℕ) (hk : 0 < k) (m Δ : ℤ)
    (hd : (h.gcd k : ℤ) ∣ Δ) :
    let g := h.gcd k
    (∃ n : ℤ, (h : ℤ)*m - (k : ℤ)*n = Δ) ↔
      ((h/g : ℕ) : ZMod (k/g)) * (m : ZMod (k/g)) = ((Δ / (g : ℤ) : ℤ) : ZMod (k/g)) := by
  dsimp only
  simp_rw [divide_shift_iff h k hk m _ Δ hd]
  exact congruence ..

theorem reconstruct_coordinate (h k : ℕ) (hk : 0 < k) (m n Δ : ℤ)
    (heq : (h : ℤ)*m - (k : ℤ)*n = Δ) :
    let g := h.gcd k
    n = (((h/g : ℕ) : ℤ)*m - Δ/(g : ℤ)) / ((k/g : ℕ) : ℤ) := by
  let g := h.gcd k
  have hd := heq ▸ shift_gcd_dvd h k m n
  have H := (divide_shift_iff h k hk m n Δ hd).mp heq
  have kp : 0 < k/g := Nat.div_pos (Nat.gcd_le_right h hk) (Nat.gcd_pos_of_pos_right h hk)
  have kn : ((k/g : ℕ) : ℤ) ≠ 0 := by exact_mod_cast kp.ne'
  change ((h/g : ℕ) : ℤ)*m - ((k/g : ℕ) : ℤ)*n = Δ/(g : ℤ) at H
  change n = _ / ((k/g : ℕ) : ℤ)
  rw [show ((h/g : ℕ) : ℤ)*m - Δ/(g : ℤ) = ((k/g : ℕ) : ℤ)*n by linarith,
    Int.mul_ediv_cancel_left _ kn]

/-- The reconstructed integer must still satisfy the original support condition. -/
theorem reduced_fiber_with_support (h k : ℕ) (hk : 0 < k) (m Δ : ℤ)
    (hd : (h.gcd k : ℤ) ∣ Δ) (support : Set ℤ) :
    let g := h.gcd k
    (∃ n ∈ support, (h : ℤ)*m - (k : ℤ)*n = Δ) ↔
      ((h/g : ℕ) : ZMod (k/g)) * (m : ZMod (k/g)) = ((Δ/(g : ℤ) : ℤ) : ZMod (k/g)) ∧
      (((h/g : ℕ) : ℤ)*m - Δ/(g : ℤ)) / ((k/g : ℕ) : ℤ) ∈ support := by
  constructor
  · rintro ⟨n, hn, eqn⟩
    exact ⟨(gcd_reduced_congruence h k hk m Δ hd).mp ⟨n, eqn⟩,
      reconstruct_coordinate h k hk m n Δ eqn ▸ hn⟩
  · rintro ⟨hc, hs⟩
    obtain ⟨n, eqn⟩ := (gcd_reduced_congruence h k hk m Δ hd).mpr hc
    exact ⟨n, (reconstruct_coordinate h k hk m n Δ eqn).symm ▸ hs, eqn⟩

theorem reduced_modulus_one (h : ℕ) (m r : ℤ) :
    ∃! n : ℤ, (h : ℤ)*m - (1 : ℤ)*n = r := by
  refine ⟨(h : ℤ)*m-r, by ring, ?_⟩
  intro n hn
  linarith

theorem six_ten_one : ¬ ∃ m n : ℤ, 6*m - 10*n = 1 := by
  omega

theorem six_ten_four (m : ℤ) :
    (∃ n : ℤ, 6*m - 10*n = 4) ↔ m % 5 = 4 := by
  constructor
  · rintro ⟨n, hn⟩
    omega
  · intro hm
    exact ⟨(3*m-2)/5, by omega⟩

theorem six_ten_witnesses :
    signedShift 6 10 (4,2) = 4 ∧ signedShift 6 10 (1,1) = -4 := by decide

end Conrey

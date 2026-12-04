module

public import W8Dual
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/- The finite inequalities in this module are an explicit interface.  The file
does not assert them for either grid.  The characteristic held fixed here is
the unnormalized frequency sum on one period. -/
namespace W10DualModes

open scoped BigOperators

noncomputable def phase (N : ℕ) (n k : ℤ) : ℝ :=
  2 * Real.pi * (n : ℝ) * (k : ℝ) / (N : ℝ)

noncomputable def gridDFT {N : ℕ} (a : Fin N → ℝ) (n : ℤ) : ℝ :=
  ∑ k, a k * Real.cos (phase N n k.val)

noncomputable def unscaled {N : ℕ} (a v : Fin N → ℝ) (d : ℝ) (n : ℤ) : ℝ :=
  gridDFT a n + d * Real.sinc (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2 * gridDFT v n

private theorem cos_shift {N : ℕ} (hN : 0 < N) (n k q : ℤ) :
    Real.cos (phase N (n + q * N) k) = Real.cos (phase N n k) := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have harg : phase N (n + q * N) k =
      phase N n k + ((q*k : ℤ) : ℝ) * (2 * Real.pi) := by
    unfold phase
    push_cast
    field_simp

  rw [harg, Real.cos_add_int_mul_two_pi]

private theorem cos_neg_index (N : ℕ) (n k : ℤ) :
    Real.cos (phase N (-n) k) = Real.cos (phase N n k) := by
  have h : phase N (-n) k = -(phase N n k) := by unfold phase; push_cast; ring
  rw [h, Real.cos_neg]

theorem gridDFT_shift {N : ℕ} (hN : 0 < N) (a : Fin N → ℝ) (n q : ℤ) :
    gridDFT a (n + q*N) = gridDFT a n := by simp [gridDFT, cos_shift hN]

theorem gridDFT_neg {N : ℕ} (a : Fin N → ℝ) (n : ℤ) :
    gridDFT a (-n) = gridDFT a n := by simp [gridDFT, cos_neg_index]

theorem unscaled_neg {N : ℕ} (a v : Fin N → ℝ) (d : ℝ) (n : ℤ) :
    unscaled a v d (-n) = unscaled a v d n := by
  simp [unscaled, gridDFT_neg, mul_neg, neg_div, Real.sinc_neg]

theorem unscaled_zero {N : ℕ} (a v : Fin N → ℝ) (d : ℝ) :
    unscaled a v d 0 = (∑ k, a k) + d * (∑ k, v k) := by
  simp [unscaled, gridDFT, phase]

/- Express the squared sine through the periodic cosine.  This avoids a
branch on the parity of the shift and handles the Nyquist class unchanged. -/
private theorem squared_sine (N : ℕ) (n : ℤ) :
    2 * Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2 =
      1 - Real.cos (phase N n 1) := by
  let x : ℝ := Real.pi * (n : ℝ) / (N : ℝ)
  have hx : phase N n 1 = 2*x := by simp [phase,x]; ring
  rw [hx, Real.cos_two_mul]
  nlinarith [Real.sin_sq_add_cos_sq x]

theorem sinc_sq_change_index {N : ℕ} (hN : 0 < N) {n r : ℤ}
    (hn : n ≠ 0) (hr : r ≠ 0)
    (heq : Real.cos (phase N n 1) = Real.cos (phase N r 1)) :
    Real.sinc (Real.pi * (n : ℝ) / (N : ℝ))^2 =
      ((r : ℝ) / (n : ℝ))^2 * Real.sinc (Real.pi * (r : ℝ) / (N : ℝ))^2 := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hrr : (r : ℝ) ≠ 0 := by exact_mod_cast hr
  have hp := Real.pi_ne_zero
  have hs : Real.sin (Real.pi * (n : ℝ) / (N : ℝ)) ^ 2 =
      Real.sin (Real.pi * (r : ℝ) / (N : ℝ)) ^ 2 := by
    linarith [squared_sine N n, squared_sine N r]
  rw [Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero hp hnr) hNr),
      Real.sinc_of_ne_zero (div_ne_zero (mul_ne_zero hp hrr) hNr)]
  simp only [div_pow, mul_pow]
  rw [hs]
  field_simp


theorem unscaled_nonzero_multiple {N : ℕ} (hN : 0 < N) (a v : Fin N → ℝ) (d : ℝ)
    (q : ℤ) (hq : q ≠ 0) : unscaled a v d (q*N) = ∑ k, a k := by
  have hNr : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have harg : Real.pi * ((q * (N : ℤ) : ℤ) : ℝ) / (N : ℝ) = (q : ℝ)*Real.pi := by
    push_cast
    field_simp

  have hs : Real.sinc ((q : ℝ)*Real.pi) = 0 := by
    rw [Real.sinc_of_ne_zero (mul_ne_zero hqR Real.pi_ne_zero), Real.sin_int_mul_pi]
    simp
  have ha := gridDFT_shift hN a 0 q
  simp only [zero_add] at ha
  rw [unscaled, harg, hs, ha]
  simp [gridDFT, phase]

/- A canonical sign and closest residue exist by Euclidean division. An
explicit multiple decomposition avoids relying on a cast of Nat subtraction. -/
theorem representative {N n : ℕ} (hN : 0 < N) (hrem : n % N ≠ 0) :
    ∃ r : ℕ, 1 ≤ r ∧ 2*r ≤ N ∧ r ≤ n ∧
      (∃ q : ℤ, (n : ℤ) = (r : ℤ) + q * N ∨ (n : ℤ) = -(r : ℤ) + q*N) := by
  let j := n % N
  have hj : j < N := Nat.mod_lt _ hN
  have hjpos : 0 < j := Nat.pos_of_ne_zero hrem
  have hjn : j ≤ n := Nat.mod_le _ _
  have hdiv : j + N*(n/N) = n := Nat.mod_add_div _ _
  have hdivZ : (j : ℤ) + (N : ℤ)*(n/N : ℕ) = (n : ℤ) := by exact_mod_cast hdiv
  by_cases hhalf : 2*j ≤ N
  · exact ⟨j, hjpos, hhalf, hjn, (n/N : ℕ), Or.inl (by linarith [hdivZ, mul_comm (N:ℤ) ((n/N:ℕ):ℤ)])⟩
  · refine ⟨N-j, by omega, by omega, by omega, ((n/N:ℕ):ℤ)+1, Or.inr ?_⟩
    rw [Nat.cast_sub hj.le]
    linarith [hdivZ, mul_comm (N:ℤ) ((n/N:ℕ):ℤ), add_mul ((n/N:ℕ):ℤ) 1 (N:ℤ)]

private theorem representative_step {N : ℕ} (hN : 0 < N) (a v : Fin N → ℝ) (d : ℝ)
    {n r : ℕ} (hr : 1 ≤ r) (hle : r ≤ n) (q : ℤ)
    (hrep : (n : ℤ) = (r : ℤ) + q*N ∨ (n : ℤ) = -(r : ℤ) + q*N)
    (ha : 0 ≤ gridDFT a r) (hb : 0 ≤ unscaled a v d r) :
    0 ≤ unscaled a v d n := by
  have hf (b : Fin N → ℝ) : gridDFT b n = gridDFT b r := by
    rcases hrep with h | h
    · rw [h, gridDFT_shift hN]
    · rw [h, gridDFT_shift hN, gridDFT_neg]
  have hc : Real.cos (phase N n 1) = Real.cos (phase N r 1) := by
    rcases hrep with h | h
    · rw [h, cos_shift hN]
    · rw [h, cos_shift hN, cos_neg_index]
  have hr' : (r : ℤ) ≠ 0 := by omega
  have hn' : (n : ℤ) ≠ 0 := by omega
  have hratio := sinc_sq_change_index hN hn' hr' hc
  push_cast at hratio
  have hnR : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hrR : 0 ≤ (r:ℝ) := by positivity
  have hleR : (r:ℝ) ≤ (n:ℝ) := by exact_mod_cast hle
  have h := W8Dual.all_modes_nonnegative ha (show
      0 ≤ gridDFT a r + d * Real.sinc (Real.pi*(r:ℝ)/(N:ℝ))^2 * gridDFT v r by
        simpa [unscaled] using hb) hnR hrR hleR
  unfold unscaled
  push_cast
  rw [hf a, hf v, hratio]
  convert h using 1 ; ring

theorem all_integer_coefficients {N : ℕ} (hN : 0 < N) (a v : Fin N → ℝ) (d : ℝ)
    (hd : 0 ≤ d) (ha : ∀ k, 0 ≤ a k) (hv : ∀ k, 0 ≤ v k)
    (hfinite : ∀ r : ℕ, 1 ≤ r → 2*r ≤ N → 0 ≤ gridDFT a r ∧ 0 ≤ unscaled a v d r) :
    ∀ n : ℤ, 0 ≤ unscaled a v d n := by
  have hnat (n : ℕ) : 0 ≤ unscaled a v d n := by
    by_cases hz : n = 0
    · subst n
      simp only [Nat.cast_zero, unscaled_zero]
      exact add_nonneg (Finset.sum_nonneg (fun i _ => ha i)) (mul_nonneg hd (Finset.sum_nonneg (fun i _ => hv i)))
    by_cases hm : n % N = 0
    · have hfac : N * (n/N) = n := by simpa [hm] using Nat.mod_add_div n N
      have hcast : (n:ℤ) = ((n/N:ℕ):ℤ) * N := by exact_mod_cast (by simpa [mul_comm] using hfac.symm : n=(n/N)*N)
      have hq : ((n/N:ℕ):ℤ) ≠ 0 := by
        intro h; rw [h, zero_mul] at hcast; exact hz (by exact_mod_cast hcast)
      rw [hcast, unscaled_nonzero_multiple hN a v d _ hq]
      exact Finset.sum_nonneg (fun i _ => ha i)
    · obtain ⟨r, hr, hrN, hrn, q, hq⟩ := representative hN hm
      exact representative_step hN a v d hr hrn q hq (hfinite r hr hrN).1 (hfinite r hr hrN).2
  intro n
  cases n with
  | ofNat m => exact hnat m
  | negSucc m =>
    change 0 ≤ unscaled a v d (-((m+1:ℕ):ℤ))
    rw [unscaled_neg]
    exact hnat _

end W10DualModes

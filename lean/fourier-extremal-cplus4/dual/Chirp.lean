import ModeNodes
open Real Finset
noncomputable section
namespace SplineGap.Dual
def rotation (n : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (((π/(4*n)*k : ℝ):ℂ)*Complex.I)
theorem rotationNorm (n : ℕ) (k : ℤ) : ‖rotation n k‖=1 := Complex.norm_exp_ofReal_mul_I _
theorem rotationZero (n : ℕ) : rotation n 0=1 := by simp [rotation]
theorem rotationAdd (n : ℕ) (k m : ℤ) : rotation n (k+m)=rotation n k*rotation n m := by
  unfold rotation
  rw [←Complex.exp_add]
  congr 1
  push_cast; ring
theorem rotationMod (n : ℕ) (hn : 0<n) (k : ℤ) : rotation n (k%(8*n))=rotation n k := by
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have onePeriod : rotation n (8*(n:ℤ)*(k/(8*n)))=1 := by
    unfold rotation
    have h : π/(4*n)*((8*(n:ℤ)*(k/(8*n)):ℤ):ℝ)=(k/(8*n):ℤ)*(2*π:ℝ) := by
      push_cast; field_simp; ring
    rw [h]
    simpa only [Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_ofNat,mul_assoc] using
      (Complex.exp_int_mul_two_pi_mul_I (k/(8*n)))
  calc
    _ = rotation n (k%(8*n))*rotation n (8*(n:ℤ)*(k/(8*n))) := by rw [onePeriod,mul_one]
    _ = rotation n k := by rw [←rotationAdd,Int.emod_add_mul_ediv]

theorem phaseTableError {n : ℕ} (t : ℕ → ℂ) (s : ℂ) {e a b : ℝ}
    (t0 : t 0=1) (seed : ‖s-rotation n 1‖≤a)
    (sz : ∀ j<8*n, ‖t j‖≤2)
    (step : ∀ j, j+1<8*n → ‖t (j+1)-t j*s‖≤b)
    (budget : b+2*a≤e) : ∀ j<8*n, ‖t j-rotation n j‖≤j*e := by
  intro j
  induction j with
  | zero => intro _; simp [t0,rotationZero]
  | succ j ih =>
    intro h
    have hj : j<8*n := by omega
    rw [Nat.cast_succ,rotationAdd]
    have eqc : t (j+1)-rotation n j*rotation n 1 =
        (t (j+1)-t j*s)+t j*(s-rotation n 1)+(t j-rotation n j)*rotation n 1 := by ring
    rw [eqc]
    calc
      _ ≤ (‖t (j+1)-t j*s‖+‖t j*(s-rotation n 1)‖)+‖(t j-rotation n j)*rotation n 1‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (b+2*a)+(j:ℝ)*e := by
        rw [norm_mul,norm_mul,rotationNorm,mul_one]
        exact add_le_add (add_le_add (step j h) (mul_le_mul (sz j hj) seed (norm_nonneg _) (by norm_num))) (ih hj)
      _ ≤ _ := by push_cast; linarith

def amp (n : ℕ) (w : ℕ → ℝ) (k : ℕ) := w k/S (oddMode k/(4*n))^2
theorem chirpNode (L n : ℕ) (w : ℕ → ℝ) (j : ℕ) :
    node L n w j = 2/(L:ℝ)*(rotation n (2*(j*j+j:ℕ))*
      ∑ k ∈ range n, (amp n w k:ℂ)*rotation n (2*(k*k:ℕ))*
      rotation n (-2*((j:ℤ)-k)^2)).re := by
  unfold node
  congr 1
  rw [mul_sum,Complex.re_sum]
  apply sum_congr rfl
  intro k _
  have eqz : rotation n (2*(j*j+j:ℕ))*((amp n w k:ℂ)*rotation n (2*(k*k:ℕ))*
      rotation n (-2*((j:ℤ)-k)^2)) =
      (amp n w k:ℂ)*rotation n (2*(2*(k:ℤ)+1)*j) := by
    rw [show 2*(2*(k:ℤ)+1)*j=(2:ℤ)*(j*j+j)+2*(k*k)+(-2*((j:ℤ)-k)^2) by ring,rotationAdd,rotationAdd]
    push_cast; ring
  rw [eqz,Complex.re_ofReal_mul]
  unfold rotation amp oddMode
  rw [Complex.exp_ofReal_mul_I_re]
  congr 2
  push_cast; ring
end SplineGap.Dual

import ModeNodes
open MeasureTheory Set Real Finset
noncomputable section
set_option maxHeartbeats 1300000
namespace SplineGap.Dual
private theorem characterReal (j : ℤ) (a : ℝ) :
    (fourier j (a:UnitAddCircle)).re=cos (2*π*j*a) := by
  rw [fourier_coe_apply]
  rw [show 2*(π:ℂ)*Complex.I*j*a/(1:ℝ) = ((2*π*j*a:ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.exp_ofReal_mul_I_re _
theorem nodalSum (L n : ℕ) (hn : 0<n) (hL : 0<L) (w : ℕ → ℝ) (j : ℤ) :
    (∑ i : Fin (2*n), base n w i*(fourier j ((center (2*n) i):UnitAddCircle)).re) =
      L*inode L n w j := by
  let a := fun k : ℕ => w k/S (oddMode k/(4*n))^2*cos (π*oddMode k*j/(2*n))
  have hn' : (n:ℝ)≠0 := by exact_mod_cast hn.ne'
  have hL' : (L:ℝ)≠0 := by exact_mod_cast hL.ne'
  have mode (i : Fin (2*n)) : base n w i*(fourier j ((center (2*n) i):UnitAddCircle)).re =
      a (mirror n i) := by
    unfold base a; rw [characterReal]
    apply congrArg (fun z : ℝ => (w (mirror n i)/S (oddMode (mirror n i)/(4*n))^2)*z)
    rcases mirror_eq n i with h|h
    · rw [h.1]; apply congrArg cos; unfold center oddMode; push_cast; field_simp
    · rw [h.1]
      have eqA : 2*π*j*center (2*n) i =
          -(π*oddMode (2*n-1-i.val)*j/(2*n)) + j*(2*π) := by
        unfold center oddMode
        rw [Nat.cast_sub (by have := i.isLt; omega),Nat.cast_sub (by omega : 1≤2*n)]
        push_cast; field_simp; ring
      rw [eqA,cos_add_int_mul_two_pi,cos_neg]
  simp_rw [mode]
  change (∑ i : Fin (2*n), (fun k => a (mirror n k)) i.val)=_
  rw [Fin.sum_univ_eq_sum_range (fun k => a (mirror n k)),show 2*n=n+n by omega,Finset.sum_range_add]
  have low : ∀ i<n, mirror n i=i := by intro i hi; unfold mirror; omega
  have high : ∀ i<n, mirror n (n+i)=n-1-i := by intro i hi; unfold mirror; omega
  rw [sum_congr rfl (fun i hi => congrArg a (low i (mem_range.mp hi))),
    sum_congr rfl (fun i hi => congrArg a (high i (mem_range.mp hi))),Finset.sum_range_reflect]
  unfold inode
  rw [←mul_assoc,show (L:ℝ)*(2/L)=2 by field_simp]
  ring
end SplineGap.Dual

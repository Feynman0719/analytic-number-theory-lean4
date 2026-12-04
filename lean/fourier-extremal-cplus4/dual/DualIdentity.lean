import NodalSum
import DualTransform
open MeasureTheory Set Real Finset FourierTransform
noncomputable section
set_option maxHeartbeats 2200000
namespace SplineGap.Dual
theorem spectrumMomentReal {L n : ℕ} [NeZero (2*n)] (hL : 0<L) (hLn : L≤n)
    (w : ℕ → ℝ) (hw : ∀ k<n, -3≤w k ∧ w k≤1) (plateau : ∀ k<L,w k=1) (x : ℝ) :
    (moment (spectrum L n w) (2*π*x)).re = test L n (node L n w) x := by
  have hn : 0<n := by omega
  let y := x/(L:ℝ)
  let v := 2*(n:ℝ)*y
  have e := congrArg Complex.re (spectrumTransform hL hLn w hw plateau x)
  simp only [Complex.re_sum,Complex.mul_re,Complex.natCast_re,Complex.natCast_im,Complex.ofReal_re,
    Complex.ofReal_im,Nat.cast_mul,Nat.cast_ofNat,zero_mul,sub_zero,chord,Complex.add_re] at e
  change (L:ℝ)*_ = ∑ i : Fin (2*n), (base n w i*S y)*
    ((1-Int.fract v)*(fourier ⌊v⌋ ((center (2*n) i):UnitAddCircle)).re+
    Int.fract v*(fourier (⌊v⌋+1) ((center (2*n) i):UnitAddCircle)).re) at e
  let u := fun (i : Fin (2*n)) (k : ℤ) => base n w i*(fourier k ((center (2*n) i):UnitAddCircle)).re
  have term (i : Fin (2*n)) : (base n w i*S y)*
    ((1-Int.fract v)*(fourier ⌊v⌋ ((center (2*n) i):UnitAddCircle)).re+
    Int.fract v*(fourier (⌊v⌋+1) ((center (2*n) i):UnitAddCircle)).re) =
    S y*((1-Int.fract v)*u i ⌊v⌋+Int.fract v*u i (⌊v⌋+1)) := by unfold u; ring
  simp_rw [term] at e
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,nodalSum L n hn hL w,nodalSum L n hn hL w] at e
  change _ = S y * polygon n (node L n w) y
  rw [←inodePolygon hn w]
  unfold interpolate
  have hL' : (L:ℝ)≠0 := by exact_mod_cast hL.ne'
  apply mul_left_cancel₀ hL'
  rw [e]
  dsimp [v]; ring
theorem spectralNodes {L n : ℕ} [NeZero (2*n)] (hL : 0<L) (hLn : L≤n)
    (w : ℕ → ℝ) (hw : ∀ k<n, -3≤w k ∧ w k≤1) (plateau : ∀ k<L,w k=1)
    {r : ℝ} (hr : 0<r)
    (nodes : ∀ j<n, S ((j:ℝ)/(2*n))*max |node L n w j| |node L n w (j+1)| < 1/r) :
    r < 1/Cplus4 ∧ 1/Cplus4 < 8510511196544499/10^16 := by
  have hn : 0<n := by omega
  obtain ⟨B,hB,hk⟩ := nodeStrictBound (L := (L:ℝ)) hn _ nodes
  refine ⟨globalLower (spectrumIntegrable hL hn hw) ?_ ?_ hr hB,unconditional⟩
  · filter_upwards with t
    split_ifs with h
    · exact (spectrumBox hn hw t).2
    · exact (spectrumBox hn hw t).1 (le_of_not_gt h)
  · intro x
    have eqM := momentFourier (spectrum L n w) (2*π*(-x))
    rw [show -(2*π*(-x))/(2*π)=x by field_simp] at eqM
    unfold kernel
    rw [←eqM,spectrumMomentReal hL hLn w hw plateau]
    exact hk (-x)
end SplineGap.Dual

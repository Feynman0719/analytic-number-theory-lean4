import Chirp
open Real
noncomputable section
namespace SplineGap.Dual
theorem sineProjection {n : ℕ} {m : ℤ} (z : ℂ) {e : ℝ} (hz : ‖z-rotation n m‖≤e) :
    |z.im - sin (π/(4*n)*m)|≤e := by
  have h := (Complex.abs_im_le_norm (z-rotation n m)).trans hz
  simpa only [rotation,Complex.sub_im,Complex.exp_ofReal_mul_I_im] using h

theorem sincEnvelope {u t a s e : ℝ} (ht : 0<t) (ha : 0<a) (hx : a≤t)
    (hs : |s-sin t|≤e) (hpos : 0≤s+e) (hu : u=t) :
    sinc u ≤ (s+e)/a := by
  rw [hu,sinc_of_ne_zero ht.ne']
  have he : sin t ≤ s+e := by have h := (abs_le.mp hs).1; linarith
  exact (div_le_div_of_nonneg_right he ht.le).trans (div_le_div_of_nonneg_left hpos ha hx)
end SplineGap.Dual

import DualDensity
open MeasureTheory Real Set FourierTransform
noncomputable section
namespace SplineGap.Dual
theorem spectrumTransform {L n : ℕ} [NeZero (2*n)] (hL : 0<L) (hLn : L≤n)
    (w : ℕ → ℝ) (boxH : ∀ k<n, -3≤w k ∧ w k≤1) (plateau : ∀ k<L, w k=1) (x : ℝ) :
    (L:ℂ)*moment (spectrum L n w) (2*π*x) =
    ∑ i : Fin (2*n), ((base n w i*S (x/L):ℝ):ℂ)*chord (center (2*n) i) ((2*n:ℕ)*(x/L)) := by
  have hn : 0<n := by omega
  have e := densityCells hL hLn w plateau
  have hi := (spectrumIntegrable hL hn boxH).congr e.symm
  have h := fiberIntegral (2*n) (by exact_mod_cast hL : (0:ℝ)<L) (base n w) hi x
  have m : moment (stepFunction L (fiberCoeff (2*n) (base n w))) (2*π*x) =
      moment (spectrum L n w) (2*π*x) := by
    unfold moment
    apply integral_congr_ae
    filter_upwards [e] with t ht
    rw [ht]
  simpa only [m,Complex.ofReal_natCast] using h
end SplineGap.Dual

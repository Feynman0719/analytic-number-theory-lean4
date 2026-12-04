import Chirp
open Real
noncomputable section
namespace SplineGap.Dual
theorem ampFormula {n : ℕ} (hn : 0<n) (w : ℕ → ℝ) (k : ℕ) :
    amp n w k=w k*((π*oddMode k/(4*n))/sin (π*oddMode k/(4*n)))^2 := by
  have hp : 0<π*(oddMode k/(4*n)) := by unfold oddMode; positivity
  unfold amp S
  rw [sinc_of_ne_zero hp.ne',mul_div_assoc']
  rw [div_eq_mul_inv (w k),←inv_pow,inv_div]
theorem positiveRatioInterval {u v lo hi a b : ℝ}
    (hlo : 0≤lo) (ha : 0<a) (hu : lo≤u ∧ u≤hi) (hv : a≤v ∧ v≤b) :
    (lo/b)^2 ≤ (u/v)^2 ∧ (u/v)^2 ≤ (hi/a)^2 := by
  have hv' : 0<v := ha.trans_le hv.1
  have hb : 0<b := hv'.trans_le hv.2
  have hu' : 0≤u := hlo.trans hu.1
  have low := (div_le_div_of_nonneg_left hlo hv' hv.2).trans (div_le_div_of_nonneg_right hu.1 hv'.le)
  have high := (div_le_div_of_nonneg_left hu' ha hv.1).trans (div_le_div_of_nonneg_right hu.2 ha.le)
  exact ⟨pow_le_pow_left₀ (div_nonneg hlo hb.le) low 2,
    pow_le_pow_left₀ (div_nonneg hu' hv'.le) high 2⟩
theorem intervalProductError {w v l h z e : ℝ} (hv : l≤v ∧ v≤h)
    (hl : |z-w*l|≤e) (hh : |z-w*h|≤e) : |z-w*v|≤e := by
  rw [abs_le] at hl hh ⊢
  rcases le_or_gt 0 w with hw|hw
  · constructor <;> linarith [mul_le_mul_of_nonneg_left hv.1 hw,mul_le_mul_of_nonneg_left hv.2 hw]
  · constructor <;> linarith [mul_le_mul_of_nonpos_left hv.1 hw.le,mul_le_mul_of_nonpos_left hv.2 hw.le]
end SplineGap.Dual

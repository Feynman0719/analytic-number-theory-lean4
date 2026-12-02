import DHCompletion
open Complex
noncomputable section
namespace RMap
theorem primitiveSeries (k : ℝ) {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n : ℕ ↦ coeff k n) s ∧
    f k s = LSeries (fun n : ℕ ↦ coeff k n) s :=
  ⟨ZMod.LSeriesSummable_of_one_lt_re _ hs,ZMod.LFunction_eq_LSeries _ hs⟩
theorem completedIdentification (k : ℝ) (s : ℂ) :
    f k s = xi k s / (5:ℂ)^(s/2) / Gammaℝ (s+1) := by
  rw [xi,mul_div_cancel_left₀ _ (Complex.cpow_ne_zero_iff.mpr (Or.inl (by norm_num)))]
  exact ZMod.LFunction_eq_completed_div_gammaFactor_odd (oddCoeff k) s
theorem slopes : 0 < slope 1 ∧ slope (-1) = -1 / slope 1 := by
  have hp : 0 < phi := by unfold phi; positivity
  have h : phi < Real.sqrt (1+phi^2) := (Real.lt_sqrt hp.le).mpr (by linarith)
  have hpos : 0 < slope 1 := by unfold slope; linarith
  exact ⟨hpos,(eq_div_iff hpos.ne').mpr reciprocal⟩
end RMap

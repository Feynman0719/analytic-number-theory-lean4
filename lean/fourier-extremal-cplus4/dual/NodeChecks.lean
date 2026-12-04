import WitnessData
namespace SplineGap.Dual.Witness
def cellCheck (i : ℕ) := amplitudeCheck i && xCheck i && hCheck i && hCheck (i+32768) && finalCheck i
theorem cellParts {i : ℕ} (h : cellCheck i=true) :
    amplitudeCheck i=true ∧ xCheck i=true ∧ hCheck i=true ∧ hCheck (i+32768)=true ∧ finalCheck i=true := by
  simpa only [cellCheck,Bool.and_eq_true,and_assoc] using h
end SplineGap.Dual.Witness

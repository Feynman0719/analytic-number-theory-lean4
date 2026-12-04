import FinalWitness
import PhaseChecks
import AllCells
namespace SplineGap.Dual
theorem unconditionalTwoSided :
    (5319:ℝ)/6250 < 1/SplineGap.Cplus4 ∧
    1/SplineGap.Cplus4 < (8510511196544499:ℝ)/10^16 :=
  Witness.establish (ph:=Witness.allPhaseChecks) Witness.allCellChecks
#print axioms SplineGap.Dual.unconditionalTwoSided
end SplineGap.Dual

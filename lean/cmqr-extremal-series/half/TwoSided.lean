import Assembly
import PackedCover
open Real FourierTransform
noncomputable section
namespace CMQR
open Staircase
set_option maxRecDepth 100000
theorem stairNumerical (x : ℝ) :
    2*π*‖𝓕 (fun t => (stair delta vs 1 0 t:ℂ)) x‖ ≤ 122865/100000 :=
  stairNormOfData vs p (by decide +kernel) (by decide +kernel) positive x
theorem D_half_two_sided : 6624/10000 < D (1/2) ∧ D (1/2) < 664360599/1000000000 :=
  twoSidedOfStair vs (by decide +kernel) stairNumerical
end CMQR

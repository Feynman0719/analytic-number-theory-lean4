import StairData
open SplineGap
noncomputable section
namespace CMQR.Staircase
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
theorem abCheck : ab p = (aa,bb) := by decide +kernel
end CMQR.Staircase

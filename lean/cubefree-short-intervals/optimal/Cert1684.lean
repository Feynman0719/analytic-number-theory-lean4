import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1684 1684 1700
theorem check1684 : traverse 1700 16 1684=true := by
  apply advance (j:=1700) (by decide) (by decide) row1684
  exact arrived
end Cubefree.Compact

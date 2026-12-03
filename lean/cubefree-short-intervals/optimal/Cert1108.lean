import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1108 1108 1112
certify_cell row1112 1112 1116
certify_cell row1116 1116 1120
theorem check1108 : traverse 1120 12 1108=true := by
  apply advance (j:=1112) (by decide) (by decide) row1108
  apply advance (j:=1116) (by decide) (by decide) row1112
  apply advance (j:=1120) (by decide) (by decide) row1116
  exact arrived
end Cubefree.Compact

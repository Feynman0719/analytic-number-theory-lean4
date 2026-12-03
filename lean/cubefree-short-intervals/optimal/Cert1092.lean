import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1092 1092 1096
certify_cell row1096 1096 1100
certify_cell row1100 1100 1104
certify_cell row1104 1104 1108
theorem check1092 : traverse 1108 16 1092=true := by
  apply advance (j:=1096) (by decide) (by decide) row1092
  apply advance (j:=1100) (by decide) (by decide) row1096
  apply advance (j:=1104) (by decide) (by decide) row1100
  apply advance (j:=1108) (by decide) (by decide) row1104
  exact arrived
end Cubefree.Compact

import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1120 1120 1128
certify_cell row1128 1128 1136
certify_cell row1136 1136 1144
certify_cell row1144 1144 1152
certify_cell row1152 1152 1160
certify_cell row1160 1160 1168
theorem check1120 : traverse 1168 48 1120=true := by
  apply advance (j:=1128) (by decide) (by decide) row1120
  apply advance (j:=1136) (by decide) (by decide) row1128
  apply advance (j:=1144) (by decide) (by decide) row1136
  apply advance (j:=1152) (by decide) (by decide) row1144
  apply advance (j:=1160) (by decide) (by decide) row1152
  apply advance (j:=1168) (by decide) (by decide) row1160
  exact arrived
end Cubefree.Compact

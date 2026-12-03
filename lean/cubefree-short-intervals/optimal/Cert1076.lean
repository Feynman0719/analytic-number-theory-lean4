import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1076 1076 1080
certify_cell row1080 1080 1084
certify_cell row1084 1084 1088
certify_cell row1088 1088 1092
theorem check1076 : traverse 1092 16 1076=true := by
  apply advance (j:=1080) (by decide) (by decide) row1076
  apply advance (j:=1084) (by decide) (by decide) row1080
  apply advance (j:=1088) (by decide) (by decide) row1084
  apply advance (j:=1092) (by decide) (by decide) row1088
  exact arrived
end Cubefree.Compact

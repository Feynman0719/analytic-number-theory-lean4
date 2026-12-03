import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1060 1060 1064
certify_cell row1064 1064 1068
certify_cell row1068 1068 1072
certify_cell row1072 1072 1076
theorem check1060 : traverse 1076 16 1060=true := by
  apply advance (j:=1064) (by decide) (by decide) row1060
  apply advance (j:=1068) (by decide) (by decide) row1064
  apply advance (j:=1072) (by decide) (by decide) row1068
  apply advance (j:=1076) (by decide) (by decide) row1072
  exact arrived
end Cubefree.Compact

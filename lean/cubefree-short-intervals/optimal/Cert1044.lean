import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1044 1044 1045
certify_cell row1045 1045 1046
certify_cell row1046 1046 1047
certify_cell row1047 1047 1048
certify_cell row1048 1048 1049
certify_cell row1049 1049 1050
certify_cell row1050 1050 1051
certify_cell row1051 1051 1052
theorem check1044 : traverse 1052 8 1044=true := by
  apply advance (j:=1045) (by decide) (by decide) row1044
  apply advance (j:=1046) (by decide) (by decide) row1045
  apply advance (j:=1047) (by decide) (by decide) row1046
  apply advance (j:=1048) (by decide) (by decide) row1047
  apply advance (j:=1049) (by decide) (by decide) row1048
  apply advance (j:=1050) (by decide) (by decide) row1049
  apply advance (j:=1051) (by decide) (by decide) row1050
  apply advance (j:=1052) (by decide) (by decide) row1051
  exact arrived
end Cubefree.Compact

import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1036 1036 1037
certify_cell row1037 1037 1038
certify_cell row1038 1038 1039
certify_cell row1039 1039 1040
certify_cell row1040 1040 1041
certify_cell row1041 1041 1042
certify_cell row1042 1042 1043
certify_cell row1043 1043 1044
theorem check1036 : traverse 1044 8 1036=true := by
  apply advance (j:=1037) (by decide) (by decide) row1036
  apply advance (j:=1038) (by decide) (by decide) row1037
  apply advance (j:=1039) (by decide) (by decide) row1038
  apply advance (j:=1040) (by decide) (by decide) row1039
  apply advance (j:=1041) (by decide) (by decide) row1040
  apply advance (j:=1042) (by decide) (by decide) row1041
  apply advance (j:=1043) (by decide) (by decide) row1042
  apply advance (j:=1044) (by decide) (by decide) row1043
  exact arrived
end Cubefree.Compact

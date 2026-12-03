import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1052 1052 1053
certify_cell row1053 1053 1054
certify_cell row1054 1054 1055
certify_cell row1055 1055 1056
certify_cell row1056 1056 1057
certify_cell row1057 1057 1058
certify_cell row1058 1058 1059
certify_cell row1059 1059 1060
theorem check1052 : traverse 1060 8 1052=true := by
  apply advance (j:=1053) (by decide) (by decide) row1052
  apply advance (j:=1054) (by decide) (by decide) row1053
  apply advance (j:=1055) (by decide) (by decide) row1054
  apply advance (j:=1056) (by decide) (by decide) row1055
  apply advance (j:=1057) (by decide) (by decide) row1056
  apply advance (j:=1058) (by decide) (by decide) row1057
  apply advance (j:=1059) (by decide) (by decide) row1058
  apply advance (j:=1060) (by decide) (by decide) row1059
  exact arrived
end Cubefree.Compact

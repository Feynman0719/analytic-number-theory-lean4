import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1028 1028 1029
certify_cell row1029 1029 1030
certify_cell row1030 1030 1031
certify_cell row1031 1031 1032
certify_cell row1032 1032 1033
certify_cell row1033 1033 1034
certify_cell row1034 1034 1035
certify_cell row1035 1035 1036
theorem check1028 : traverse 1036 8 1028=true := by
  apply advance (j:=1029) (by decide) (by decide) row1028
  apply advance (j:=1030) (by decide) (by decide) row1029
  apply advance (j:=1031) (by decide) (by decide) row1030
  apply advance (j:=1032) (by decide) (by decide) row1031
  apply advance (j:=1033) (by decide) (by decide) row1032
  apply advance (j:=1034) (by decide) (by decide) row1033
  apply advance (j:=1035) (by decide) (by decide) row1034
  apply advance (j:=1036) (by decide) (by decide) row1035
  exact arrived
end Cubefree.Compact

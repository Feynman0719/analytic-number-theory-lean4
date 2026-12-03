import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1012 1012 1013
certify_cell row1013 1013 1014
certify_cell row1014 1014 1015
certify_cell row1015 1015 1016
certify_cell row1016 1016 1017
certify_cell row1017 1017 1018
certify_cell row1018 1018 1019
certify_cell row1019 1019 1020
theorem check1012 : traverse 1020 8 1012=true := by
  apply advance (j:=1013) (by decide) (by decide) row1012
  apply advance (j:=1014) (by decide) (by decide) row1013
  apply advance (j:=1015) (by decide) (by decide) row1014
  apply advance (j:=1016) (by decide) (by decide) row1015
  apply advance (j:=1017) (by decide) (by decide) row1016
  apply advance (j:=1018) (by decide) (by decide) row1017
  apply advance (j:=1019) (by decide) (by decide) row1018
  apply advance (j:=1020) (by decide) (by decide) row1019
  exact arrived
end Cubefree.Compact

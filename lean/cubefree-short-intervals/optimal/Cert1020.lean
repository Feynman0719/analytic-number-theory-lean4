import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1020 1020 1021
certify_cell row1021 1021 1022
certify_cell row1022 1022 1023
certify_cell row1023 1023 1024
certify_cell row1024 1024 1025
certify_cell row1025 1025 1026
certify_cell row1026 1026 1027
certify_cell row1027 1027 1028
theorem check1020 : traverse 1028 8 1020=true := by
  apply advance (j:=1021) (by decide) (by decide) row1020
  apply advance (j:=1022) (by decide) (by decide) row1021
  apply advance (j:=1023) (by decide) (by decide) row1022
  apply advance (j:=1024) (by decide) (by decide) row1023
  apply advance (j:=1025) (by decide) (by decide) row1024
  apply advance (j:=1026) (by decide) (by decide) row1025
  apply advance (j:=1027) (by decide) (by decide) row1026
  apply advance (j:=1028) (by decide) (by decide) row1027
  exact arrived
end Cubefree.Compact

import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row972 972 973
certify_cell row973 973 974
certify_cell row974 974 975
certify_cell row975 975 976
certify_cell row976 976 977
certify_cell row977 977 978
certify_cell row978 978 979
certify_cell row979 979 980
theorem check972 : traverse 980 8 972=true := by
  apply advance (j:=973) (by decide) (by decide) row972
  apply advance (j:=974) (by decide) (by decide) row973
  apply advance (j:=975) (by decide) (by decide) row974
  apply advance (j:=976) (by decide) (by decide) row975
  apply advance (j:=977) (by decide) (by decide) row976
  apply advance (j:=978) (by decide) (by decide) row977
  apply advance (j:=979) (by decide) (by decide) row978
  apply advance (j:=980) (by decide) (by decide) row979
  exact arrived
end Cubefree.Compact

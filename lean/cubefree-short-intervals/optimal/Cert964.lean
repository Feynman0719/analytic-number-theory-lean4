import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row964 964 965
certify_cell row965 965 966
certify_cell row966 966 967
certify_cell row967 967 968
certify_cell row968 968 969
certify_cell row969 969 970
certify_cell row970 970 971
certify_cell row971 971 972
theorem check964 : traverse 972 8 964=true := by
  apply advance (j:=965) (by decide) (by decide) row964
  apply advance (j:=966) (by decide) (by decide) row965
  apply advance (j:=967) (by decide) (by decide) row966
  apply advance (j:=968) (by decide) (by decide) row967
  apply advance (j:=969) (by decide) (by decide) row968
  apply advance (j:=970) (by decide) (by decide) row969
  apply advance (j:=971) (by decide) (by decide) row970
  apply advance (j:=972) (by decide) (by decide) row971
  exact arrived
end Cubefree.Compact

import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row980 980 981
certify_cell row981 981 982
certify_cell row982 982 983
certify_cell row983 983 984
certify_cell row984 984 985
certify_cell row985 985 986
certify_cell row986 986 987
certify_cell row987 987 988
theorem check980 : traverse 988 8 980=true := by
  apply advance (j:=981) (by decide) (by decide) row980
  apply advance (j:=982) (by decide) (by decide) row981
  apply advance (j:=983) (by decide) (by decide) row982
  apply advance (j:=984) (by decide) (by decide) row983
  apply advance (j:=985) (by decide) (by decide) row984
  apply advance (j:=986) (by decide) (by decide) row985
  apply advance (j:=987) (by decide) (by decide) row986
  apply advance (j:=988) (by decide) (by decide) row987
  exact arrived
end Cubefree.Compact

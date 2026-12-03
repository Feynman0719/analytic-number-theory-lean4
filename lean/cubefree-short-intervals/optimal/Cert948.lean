import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row948 948 949
certify_cell row949 949 950
certify_cell row950 950 951
certify_cell row951 951 952
certify_cell row952 952 953
certify_cell row953 953 954
certify_cell row954 954 955
certify_cell row955 955 956
theorem check948 : traverse 956 8 948=true := by
  apply advance (j:=949) (by decide) (by decide) row948
  apply advance (j:=950) (by decide) (by decide) row949
  apply advance (j:=951) (by decide) (by decide) row950
  apply advance (j:=952) (by decide) (by decide) row951
  apply advance (j:=953) (by decide) (by decide) row952
  apply advance (j:=954) (by decide) (by decide) row953
  apply advance (j:=955) (by decide) (by decide) row954
  apply advance (j:=956) (by decide) (by decide) row955
  exact arrived
end Cubefree.Compact

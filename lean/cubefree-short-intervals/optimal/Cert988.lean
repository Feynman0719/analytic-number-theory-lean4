import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row988 988 989
certify_cell row989 989 990
certify_cell row990 990 991
certify_cell row991 991 992
certify_cell row992 992 993
certify_cell row993 993 994
certify_cell row994 994 995
certify_cell row995 995 996
theorem check988 : traverse 996 8 988=true := by
  apply advance (j:=989) (by decide) (by decide) row988
  apply advance (j:=990) (by decide) (by decide) row989
  apply advance (j:=991) (by decide) (by decide) row990
  apply advance (j:=992) (by decide) (by decide) row991
  apply advance (j:=993) (by decide) (by decide) row992
  apply advance (j:=994) (by decide) (by decide) row993
  apply advance (j:=995) (by decide) (by decide) row994
  apply advance (j:=996) (by decide) (by decide) row995
  exact arrived
end Cubefree.Compact

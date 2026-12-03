import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row996 996 997
certify_cell row997 997 998
certify_cell row998 998 999
certify_cell row999 999 1000
certify_cell row1000 1000 1001
certify_cell row1001 1001 1002
certify_cell row1002 1002 1003
certify_cell row1003 1003 1004
theorem check996 : traverse 1004 8 996=true := by
  apply advance (j:=997) (by decide) (by decide) row996
  apply advance (j:=998) (by decide) (by decide) row997
  apply advance (j:=999) (by decide) (by decide) row998
  apply advance (j:=1000) (by decide) (by decide) row999
  apply advance (j:=1001) (by decide) (by decide) row1000
  apply advance (j:=1002) (by decide) (by decide) row1001
  apply advance (j:=1003) (by decide) (by decide) row1002
  apply advance (j:=1004) (by decide) (by decide) row1003
  exact arrived
end Cubefree.Compact

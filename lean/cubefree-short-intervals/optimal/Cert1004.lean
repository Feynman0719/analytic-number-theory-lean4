import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1004 1004 1005
certify_cell row1005 1005 1006
certify_cell row1006 1006 1007
certify_cell row1007 1007 1008
certify_cell row1008 1008 1009
certify_cell row1009 1009 1010
certify_cell row1010 1010 1011
certify_cell row1011 1011 1012
theorem check1004 : traverse 1012 8 1004=true := by
  apply advance (j:=1005) (by decide) (by decide) row1004
  apply advance (j:=1006) (by decide) (by decide) row1005
  apply advance (j:=1007) (by decide) (by decide) row1006
  apply advance (j:=1008) (by decide) (by decide) row1007
  apply advance (j:=1009) (by decide) (by decide) row1008
  apply advance (j:=1010) (by decide) (by decide) row1009
  apply advance (j:=1011) (by decide) (by decide) row1010
  apply advance (j:=1012) (by decide) (by decide) row1011
  exact arrived
end Cubefree.Compact

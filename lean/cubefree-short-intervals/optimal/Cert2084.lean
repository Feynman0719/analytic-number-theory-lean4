import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row2084 2084 2116
certify_cell row2116 2116 2148
certify_cell row2148 2148 2180
certify_cell row2180 2180 2212
certify_cell row2212 2212 2244
certify_cell row2244 2244 2276
theorem check2084 : traverse 2276 192 2084=true := by
  apply advance (j:=2116) (by decide) (by decide) row2084
  apply advance (j:=2148) (by decide) (by decide) row2116
  apply advance (j:=2180) (by decide) (by decide) row2148
  apply advance (j:=2212) (by decide) (by decide) row2180
  apply advance (j:=2244) (by decide) (by decide) row2212
  apply advance (j:=2276) (by decide) (by decide) row2244
  exact arrived
end Cubefree.Compact

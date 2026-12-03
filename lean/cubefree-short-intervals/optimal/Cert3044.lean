import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row3044 3044 3076
certify_cell row3076 3076 3108
certify_cell row3108 3108 3140
certify_cell row3140 3140 3172
certify_cell row3172 3172 3204
certify_cell row3204 3204 3236
theorem check3044 : traverse 3236 192 3044=true := by
  apply advance (j:=3076) (by decide) (by decide) row3044
  apply advance (j:=3108) (by decide) (by decide) row3076
  apply advance (j:=3140) (by decide) (by decide) row3108
  apply advance (j:=3172) (by decide) (by decide) row3140
  apply advance (j:=3204) (by decide) (by decide) row3172
  apply advance (j:=3236) (by decide) (by decide) row3204
  exact arrived
end Cubefree.Compact

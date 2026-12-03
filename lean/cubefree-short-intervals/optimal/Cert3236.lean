import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row3236 3236 3268
certify_cell row3268 3268 3300
certify_cell row3300 3300 3332
certify_cell row3332 3332 3364
certify_cell row3364 3364 3396
certify_cell row3396 3396 3428
theorem check3236 : traverse 3428 192 3236=true := by
  apply advance (j:=3268) (by decide) (by decide) row3236
  apply advance (j:=3300) (by decide) (by decide) row3268
  apply advance (j:=3332) (by decide) (by decide) row3300
  apply advance (j:=3364) (by decide) (by decide) row3332
  apply advance (j:=3396) (by decide) (by decide) row3364
  apply advance (j:=3428) (by decide) (by decide) row3396
  exact arrived
end Cubefree.Compact

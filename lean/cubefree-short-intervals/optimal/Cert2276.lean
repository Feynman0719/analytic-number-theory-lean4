import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row2276 2276 2308
certify_cell row2308 2308 2340
certify_cell row2340 2340 2372
certify_cell row2372 2372 2404
certify_cell row2404 2404 2436
certify_cell row2436 2436 2468
theorem check2276 : traverse 2468 192 2276=true := by
  apply advance (j:=2308) (by decide) (by decide) row2276
  apply advance (j:=2340) (by decide) (by decide) row2308
  apply advance (j:=2372) (by decide) (by decide) row2340
  apply advance (j:=2404) (by decide) (by decide) row2372
  apply advance (j:=2436) (by decide) (by decide) row2404
  apply advance (j:=2468) (by decide) (by decide) row2436
  exact arrived
end Cubefree.Compact

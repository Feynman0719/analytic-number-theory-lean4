import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row2468 2468 2500
certify_cell row2500 2500 2532
certify_cell row2532 2532 2564
certify_cell row2564 2564 2596
certify_cell row2596 2596 2628
certify_cell row2628 2628 2660
theorem check2468 : traverse 2660 192 2468=true := by
  apply advance (j:=2500) (by decide) (by decide) row2468
  apply advance (j:=2532) (by decide) (by decide) row2500
  apply advance (j:=2564) (by decide) (by decide) row2532
  apply advance (j:=2596) (by decide) (by decide) row2564
  apply advance (j:=2628) (by decide) (by decide) row2596
  apply advance (j:=2660) (by decide) (by decide) row2628
  exact arrived
end Cubefree.Compact

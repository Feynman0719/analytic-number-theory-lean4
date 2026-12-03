import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1492 1492 1508
certify_cell row1508 1508 1524
certify_cell row1524 1524 1540
certify_cell row1540 1540 1556
certify_cell row1556 1556 1572
certify_cell row1572 1572 1588
theorem check1492 : traverse 1588 96 1492=true := by
  apply advance (j:=1508) (by decide) (by decide) row1492
  apply advance (j:=1524) (by decide) (by decide) row1508
  apply advance (j:=1540) (by decide) (by decide) row1524
  apply advance (j:=1556) (by decide) (by decide) row1540
  apply advance (j:=1572) (by decide) (by decide) row1556
  apply advance (j:=1588) (by decide) (by decide) row1572
  exact arrived
end Cubefree.Compact

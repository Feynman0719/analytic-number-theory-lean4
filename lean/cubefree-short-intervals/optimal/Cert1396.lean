import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1396 1396 1412
certify_cell row1412 1412 1428
certify_cell row1428 1428 1444
certify_cell row1444 1444 1460
certify_cell row1460 1460 1476
certify_cell row1476 1476 1492
theorem check1396 : traverse 1492 96 1396=true := by
  apply advance (j:=1412) (by decide) (by decide) row1396
  apply advance (j:=1428) (by decide) (by decide) row1412
  apply advance (j:=1444) (by decide) (by decide) row1428
  apply advance (j:=1460) (by decide) (by decide) row1444
  apply advance (j:=1476) (by decide) (by decide) row1460
  apply advance (j:=1492) (by decide) (by decide) row1476
  exact arrived
end Cubefree.Compact

import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1588 1588 1604
certify_cell row1604 1604 1620
certify_cell row1620 1620 1636
certify_cell row1636 1636 1652
certify_cell row1652 1652 1668
certify_cell row1668 1668 1684
theorem check1588 : traverse 1684 96 1588=true := by
  apply advance (j:=1604) (by decide) (by decide) row1588
  apply advance (j:=1620) (by decide) (by decide) row1604
  apply advance (j:=1636) (by decide) (by decide) row1620
  apply advance (j:=1652) (by decide) (by decide) row1636
  apply advance (j:=1668) (by decide) (by decide) row1652
  apply advance (j:=1684) (by decide) (by decide) row1668
  exact arrived
end Cubefree.Compact

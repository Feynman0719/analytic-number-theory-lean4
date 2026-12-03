import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1700 1700 1732
certify_cell row1732 1732 1764
certify_cell row1764 1764 1796
certify_cell row1796 1796 1828
certify_cell row1828 1828 1860
certify_cell row1860 1860 1892
theorem check1700 : traverse 1892 192 1700=true := by
  apply advance (j:=1732) (by decide) (by decide) row1700
  apply advance (j:=1764) (by decide) (by decide) row1732
  apply advance (j:=1796) (by decide) (by decide) row1764
  apply advance (j:=1828) (by decide) (by decide) row1796
  apply advance (j:=1860) (by decide) (by decide) row1828
  apply advance (j:=1892) (by decide) (by decide) row1860
  exact arrived
end Cubefree.Compact

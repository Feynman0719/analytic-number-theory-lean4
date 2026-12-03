import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1892 1892 1924
certify_cell row1924 1924 1956
certify_cell row1956 1956 1988
certify_cell row1988 1988 2020
certify_cell row2020 2020 2052
certify_cell row2052 2052 2084
theorem check1892 : traverse 2084 192 1892=true := by
  apply advance (j:=1924) (by decide) (by decide) row1892
  apply advance (j:=1956) (by decide) (by decide) row1924
  apply advance (j:=1988) (by decide) (by decide) row1956
  apply advance (j:=2020) (by decide) (by decide) row1988
  apply advance (j:=2052) (by decide) (by decide) row2020
  apply advance (j:=2084) (by decide) (by decide) row2052
  exact arrived
end Cubefree.Compact

import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row2852 2852 2884
certify_cell row2884 2884 2916
certify_cell row2916 2916 2948
certify_cell row2948 2948 2980
certify_cell row2980 2980 3012
certify_cell row3012 3012 3044
theorem check2852 : traverse 3044 192 2852=true := by
  apply advance (j:=2884) (by decide) (by decide) row2852
  apply advance (j:=2916) (by decide) (by decide) row2884
  apply advance (j:=2948) (by decide) (by decide) row2916
  apply advance (j:=2980) (by decide) (by decide) row2948
  apply advance (j:=3012) (by decide) (by decide) row2980
  apply advance (j:=3044) (by decide) (by decide) row3012
  exact arrived
end Cubefree.Compact

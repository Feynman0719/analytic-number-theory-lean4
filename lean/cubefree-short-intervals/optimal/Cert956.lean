import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row956 956 957
certify_cell row957 957 958
certify_cell row958 958 959
certify_cell row959 959 960
certify_cell row960 960 961
certify_cell row961 961 962
certify_cell row962 962 963
certify_cell row963 963 964
theorem check956 : traverse 964 8 956=true := by
  apply advance (j:=957) (by decide) (by decide) row956
  apply advance (j:=958) (by decide) (by decide) row957
  apply advance (j:=959) (by decide) (by decide) row958
  apply advance (j:=960) (by decide) (by decide) row959
  apply advance (j:=961) (by decide) (by decide) row960
  apply advance (j:=962) (by decide) (by decide) row961
  apply advance (j:=963) (by decide) (by decide) row962
  apply advance (j:=964) (by decide) (by decide) row963
  exact arrived
end Cubefree.Compact

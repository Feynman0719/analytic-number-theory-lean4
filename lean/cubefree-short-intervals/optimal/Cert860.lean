import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row860 860 861
certify_cell row861 861 862
certify_cell row862 862 863
certify_cell row863 863 864
certify_cell row864 864 865
certify_cell row865 865 866
certify_cell row866 866 867
certify_cell row867 867 868
theorem check860 : traverse 868 8 860=true := by
  apply advance (j:=861) (by decide) (by decide) row860
  apply advance (j:=862) (by decide) (by decide) row861
  apply advance (j:=863) (by decide) (by decide) row862
  apply advance (j:=864) (by decide) (by decide) row863
  apply advance (j:=865) (by decide) (by decide) row864
  apply advance (j:=866) (by decide) (by decide) row865
  apply advance (j:=867) (by decide) (by decide) row866
  apply advance (j:=868) (by decide) (by decide) row867
  exact arrived
end Cubefree.Compact

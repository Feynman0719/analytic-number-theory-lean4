import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row940 940 941
certify_cell row941 941 942
certify_cell row942 942 943
certify_cell row943 943 944
certify_cell row944 944 945
certify_cell row945 945 946
certify_cell row946 946 947
certify_cell row947 947 948
theorem check940 : traverse 948 8 940=true := by
  apply advance (j:=941) (by decide) (by decide) row940
  apply advance (j:=942) (by decide) (by decide) row941
  apply advance (j:=943) (by decide) (by decide) row942
  apply advance (j:=944) (by decide) (by decide) row943
  apply advance (j:=945) (by decide) (by decide) row944
  apply advance (j:=946) (by decide) (by decide) row945
  apply advance (j:=947) (by decide) (by decide) row946
  apply advance (j:=948) (by decide) (by decide) row947
  exact arrived
end Cubefree.Compact

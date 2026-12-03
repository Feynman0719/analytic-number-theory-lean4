import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row924 924 925
certify_cell row925 925 926
certify_cell row926 926 927
certify_cell row927 927 928
certify_cell row928 928 929
certify_cell row929 929 930
certify_cell row930 930 931
certify_cell row931 931 932
theorem check924 : traverse 932 8 924=true := by
  apply advance (j:=925) (by decide) (by decide) row924
  apply advance (j:=926) (by decide) (by decide) row925
  apply advance (j:=927) (by decide) (by decide) row926
  apply advance (j:=928) (by decide) (by decide) row927
  apply advance (j:=929) (by decide) (by decide) row928
  apply advance (j:=930) (by decide) (by decide) row929
  apply advance (j:=931) (by decide) (by decide) row930
  apply advance (j:=932) (by decide) (by decide) row931
  exact arrived
end Cubefree.Compact

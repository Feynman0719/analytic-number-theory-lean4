import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row932 932 933
certify_cell row933 933 934
certify_cell row934 934 935
certify_cell row935 935 936
certify_cell row936 936 937
certify_cell row937 937 938
certify_cell row938 938 939
certify_cell row939 939 940
theorem check932 : traverse 940 8 932=true := by
  apply advance (j:=933) (by decide) (by decide) row932
  apply advance (j:=934) (by decide) (by decide) row933
  apply advance (j:=935) (by decide) (by decide) row934
  apply advance (j:=936) (by decide) (by decide) row935
  apply advance (j:=937) (by decide) (by decide) row936
  apply advance (j:=938) (by decide) (by decide) row937
  apply advance (j:=939) (by decide) (by decide) row938
  apply advance (j:=940) (by decide) (by decide) row939
  exact arrived
end Cubefree.Compact

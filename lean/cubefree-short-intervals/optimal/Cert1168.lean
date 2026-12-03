import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1168 1168 1176
certify_cell row1176 1176 1184
certify_cell row1184 1184 1192
certify_cell row1192 1192 1200
certify_cell row1200 1200 1208
certify_cell row1208 1208 1216
theorem check1168 : traverse 1216 48 1168=true := by
  apply advance (j:=1176) (by decide) (by decide) row1168
  apply advance (j:=1184) (by decide) (by decide) row1176
  apply advance (j:=1192) (by decide) (by decide) row1184
  apply advance (j:=1200) (by decide) (by decide) row1192
  apply advance (j:=1208) (by decide) (by decide) row1200
  apply advance (j:=1216) (by decide) (by decide) row1208
  exact arrived
end Cubefree.Compact

import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1216 1216 1224
certify_cell row1224 1224 1232
certify_cell row1232 1232 1240
certify_cell row1240 1240 1248
certify_cell row1248 1248 1256
certify_cell row1256 1256 1264
theorem check1216 : traverse 1264 48 1216=true := by
  apply advance (j:=1224) (by decide) (by decide) row1216
  apply advance (j:=1232) (by decide) (by decide) row1224
  apply advance (j:=1240) (by decide) (by decide) row1232
  apply advance (j:=1248) (by decide) (by decide) row1240
  apply advance (j:=1256) (by decide) (by decide) row1248
  apply advance (j:=1264) (by decide) (by decide) row1256
  exact arrived
end Cubefree.Compact

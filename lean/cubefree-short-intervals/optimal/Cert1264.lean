import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1264 1264 1272
certify_cell row1272 1272 1280
certify_cell row1280 1280 1288
certify_cell row1288 1288 1296
certify_cell row1296 1296 1300
theorem check1264 : traverse 1300 36 1264=true := by
  apply advance (j:=1272) (by decide) (by decide) row1264
  apply advance (j:=1280) (by decide) (by decide) row1272
  apply advance (j:=1288) (by decide) (by decide) row1280
  apply advance (j:=1296) (by decide) (by decide) row1288
  apply advance (j:=1300) (by decide) (by decide) row1296
  exact arrived
end Cubefree.Compact

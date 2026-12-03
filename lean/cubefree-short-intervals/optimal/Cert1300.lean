import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row1300 1300 1316
certify_cell row1316 1316 1332
certify_cell row1332 1332 1348
certify_cell row1348 1348 1364
certify_cell row1364 1364 1380
certify_cell row1380 1380 1396
theorem check1300 : traverse 1396 96 1300=true := by
  apply advance (j:=1316) (by decide) (by decide) row1300
  apply advance (j:=1332) (by decide) (by decide) row1316
  apply advance (j:=1348) (by decide) (by decide) row1332
  apply advance (j:=1364) (by decide) (by decide) row1348
  apply advance (j:=1380) (by decide) (by decide) row1364
  apply advance (j:=1396) (by decide) (by decide) row1380
  exact arrived
end Cubefree.Compact

import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row3428 3428 3460
certify_cell row3460 3460 3492
certify_cell row3492 3492 3524
certify_cell row3524 3524 3556
certify_cell row3556 3556 3588
certify_cell row3588 3588 3620
theorem check3428 : traverse 3620 192 3428=true := by
  apply advance (j:=3460) (by decide) (by decide) row3428
  apply advance (j:=3492) (by decide) (by decide) row3460
  apply advance (j:=3524) (by decide) (by decide) row3492
  apply advance (j:=3556) (by decide) (by decide) row3524
  apply advance (j:=3588) (by decide) (by decide) row3556
  apply advance (j:=3620) (by decide) (by decide) row3588
  exact arrived
end Cubefree.Compact

import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row3620 3620 3652
certify_cell row3652 3652 3684
certify_cell row3684 3684 3716
certify_cell row3716 3716 3748
certify_cell row3748 3748 3752
theorem check3620 : traverse 3752 132 3620=true := by
  apply advance (j:=3652) (by decide) (by decide) row3620
  apply advance (j:=3684) (by decide) (by decide) row3652
  apply advance (j:=3716) (by decide) (by decide) row3684
  apply advance (j:=3748) (by decide) (by decide) row3716
  apply advance (j:=3752) (by decide) (by decide) row3748
  exact arrived
end Cubefree.Compact

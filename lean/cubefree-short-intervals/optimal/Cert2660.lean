import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row2660 2660 2692
certify_cell row2692 2692 2724
certify_cell row2724 2724 2756
certify_cell row2756 2756 2788
certify_cell row2788 2788 2820
certify_cell row2820 2820 2852
theorem check2660 : traverse 2852 192 2660=true := by
  apply advance (j:=2692) (by decide) (by decide) row2660
  apply advance (j:=2724) (by decide) (by decide) row2692
  apply advance (j:=2756) (by decide) (by decide) row2724
  apply advance (j:=2788) (by decide) (by decide) row2756
  apply advance (j:=2820) (by decide) (by decide) row2788
  apply advance (j:=2852) (by decide) (by decide) row2820
  exact arrived
end Cubefree.Compact

import PickCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
private theorem row876 : usable 876 877=true := by pick_cell 876 877
private theorem row877 : usable 877 878=true := by pick_cell 877 878
private theorem row878 : usable 878 879=true := by pick_cell 878 879
private theorem row879 : usable 879 880=true := by pick_cell 879 880
private theorem row880 : usable 880 881=true := by pick_cell 880 881
private theorem row881 : usable 881 882=true := by pick_cell 881 882
private theorem row882 : usable 882 883=true := by pick_cell 882 883
private theorem row883 : usable 883 884=true := by pick_cell 883 884
theorem check876 : traverse 884 8 876=true := by
  apply advance (j:=877) (by decide) (by decide) row876
  apply advance (j:=878) (by decide) (by decide) row877
  apply advance (j:=879) (by decide) (by decide) row878
  apply advance (j:=880) (by decide) (by decide) row879
  apply advance (j:=881) (by decide) (by decide) row880
  apply advance (j:=882) (by decide) (by decide) row881
  apply advance (j:=883) (by decide) (by decide) row882
  apply advance (j:=884) (by decide) (by decide) row883
  exact arrived
end Cubefree.Compact

import PickCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
private theorem row892 : usable 892 893=true := by pick_cell 892 893
private theorem row893 : usable 893 894=true := by pick_cell 893 894
private theorem row894 : usable 894 895=true := by pick_cell 894 895
private theorem row895 : usable 895 896=true := by pick_cell 895 896
private theorem row896 : usable 896 897=true := by pick_cell 896 897
private theorem row897 : usable 897 898=true := by pick_cell 897 898
private theorem row898 : usable 898 899=true := by pick_cell 898 899
private theorem row899 : usable 899 900=true := by pick_cell 899 900
theorem check892 : traverse 900 8 892=true := by
  apply advance (j:=893) (by decide) (by decide) row892
  apply advance (j:=894) (by decide) (by decide) row893
  apply advance (j:=895) (by decide) (by decide) row894
  apply advance (j:=896) (by decide) (by decide) row895
  apply advance (j:=897) (by decide) (by decide) row896
  apply advance (j:=898) (by decide) (by decide) row897
  apply advance (j:=899) (by decide) (by decide) row898
  apply advance (j:=900) (by decide) (by decide) row899
  exact arrived
end Cubefree.Compact

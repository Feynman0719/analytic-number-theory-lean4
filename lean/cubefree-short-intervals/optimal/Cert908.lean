import PickCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
private theorem row908 : usable 908 909=true := by pick_cell 908 909
private theorem row909 : usable 909 910=true := by pick_cell 909 910
private theorem row910 : usable 910 911=true := by pick_cell 910 911
private theorem row911 : usable 911 912=true := by pick_cell 911 912
private theorem row912 : usable 912 913=true := by pick_cell 912 913
private theorem row913 : usable 913 914=true := by pick_cell 913 914
private theorem row914 : usable 914 915=true := by pick_cell 914 915
private theorem row915 : usable 915 916=true := by pick_cell 915 916
theorem check908 : traverse 916 8 908=true := by
  apply advance (j:=909) (by decide) (by decide) row908
  apply advance (j:=910) (by decide) (by decide) row909
  apply advance (j:=911) (by decide) (by decide) row910
  apply advance (j:=912) (by decide) (by decide) row911
  apply advance (j:=913) (by decide) (by decide) row912
  apply advance (j:=914) (by decide) (by decide) row913
  apply advance (j:=915) (by decide) (by decide) row914
  apply advance (j:=916) (by decide) (by decide) row915
  exact arrived
end Cubefree.Compact

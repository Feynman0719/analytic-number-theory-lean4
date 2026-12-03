import PickCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
private theorem row900 : usable 900 901=true := by pick_cell 900 901
private theorem row901 : usable 901 902=true := by pick_cell 901 902
private theorem row902 : usable 902 903=true := by pick_cell 902 903
private theorem row903 : usable 903 904=true := by pick_cell 903 904
private theorem row904 : usable 904 905=true := by pick_cell 904 905
private theorem row905 : usable 905 906=true := by pick_cell 905 906
private theorem row906 : usable 906 907=true := by pick_cell 906 907
private theorem row907 : usable 907 908=true := by pick_cell 907 908
theorem check900 : traverse 908 8 900=true := by
  apply advance (j:=901) (by decide) (by decide) row900
  apply advance (j:=902) (by decide) (by decide) row901
  apply advance (j:=903) (by decide) (by decide) row902
  apply advance (j:=904) (by decide) (by decide) row903
  apply advance (j:=905) (by decide) (by decide) row904
  apply advance (j:=906) (by decide) (by decide) row905
  apply advance (j:=907) (by decide) (by decide) row906
  apply advance (j:=908) (by decide) (by decide) row907
  exact arrived
end Cubefree.Compact

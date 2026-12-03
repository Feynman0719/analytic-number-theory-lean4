import PickCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
private theorem row916 : usable 916 917=true := by pick_cell 916 917
private theorem row917 : usable 917 918=true := by pick_cell 917 918
private theorem row918 : usable 918 919=true := by pick_cell 918 919
private theorem row919 : usable 919 920=true := by pick_cell 919 920
private theorem row920 : usable 920 921=true := by pick_cell 920 921
private theorem row921 : usable 921 922=true := by pick_cell 921 922
private theorem row922 : usable 922 923=true := by pick_cell 922 923
private theorem row923 : usable 923 924=true := by pick_cell 923 924
theorem check916 : traverse 924 8 916=true := by
  apply advance (j:=917) (by decide) (by decide) row916
  apply advance (j:=918) (by decide) (by decide) row917
  apply advance (j:=919) (by decide) (by decide) row918
  apply advance (j:=920) (by decide) (by decide) row919
  apply advance (j:=921) (by decide) (by decide) row920
  apply advance (j:=922) (by decide) (by decide) row921
  apply advance (j:=923) (by decide) (by decide) row922
  apply advance (j:=924) (by decide) (by decide) row923
  exact arrived
end Cubefree.Compact

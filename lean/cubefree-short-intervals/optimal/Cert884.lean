import PickCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
private theorem row884 : usable 884 885=true := by pick_cell 884 885
private theorem row885 : usable 885 886=true := by pick_cell 885 886
private theorem row886 : usable 886 887=true := by pick_cell 886 887
private theorem row887 : usable 887 888=true := by pick_cell 887 888
private theorem row888 : usable 888 889=true := by pick_cell 888 889
private theorem row889 : usable 889 890=true := by pick_cell 889 890
private theorem row890 : usable 890 891=true := by pick_cell 890 891
private theorem row891 : usable 891 892=true := by pick_cell 891 892
theorem check884 : traverse 892 8 884=true := by
  apply advance (j:=885) (by decide) (by decide) row884
  apply advance (j:=886) (by decide) (by decide) row885
  apply advance (j:=887) (by decide) (by decide) row886
  apply advance (j:=888) (by decide) (by decide) row887
  apply advance (j:=889) (by decide) (by decide) row888
  apply advance (j:=890) (by decide) (by decide) row889
  apply advance (j:=891) (by decide) (by decide) row890
  apply advance (j:=892) (by decide) (by decide) row891
  exact arrived
end Cubefree.Compact

import ChunkCell
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace Cubefree.Compact
certify_cell row868 868 869
certify_cell row869 869 870
certify_cell row870 870 871
certify_cell row871 871 872
certify_cell row872 872 873
certify_cell row873 873 874
certify_cell row874 874 875
certify_cell row875 875 876
theorem check868 : traverse 876 8 868=true := by
  apply advance (j:=869) (by decide) (by decide) row868
  apply advance (j:=870) (by decide) (by decide) row869
  apply advance (j:=871) (by decide) (by decide) row870
  apply advance (j:=872) (by decide) (by decide) row871
  apply advance (j:=873) (by decide) (by decide) row872
  apply advance (j:=874) (by decide) (by decide) row873
  apply advance (j:=875) (by decide) (by decide) row874
  apply advance (j:=876) (by decide) (by decide) row875
  exact arrived
end Cubefree.Compact

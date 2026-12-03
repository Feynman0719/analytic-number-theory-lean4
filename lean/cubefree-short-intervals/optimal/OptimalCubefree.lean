import GlueRange
import TailInterval
import Cert764
import Cert772
import Cert780
import Cert788
import Cert796
import Cert804
import Cert812
import Cert820
import Cert828
import Cert836
import Cert844
import Cert852
import Cert860
import Cert868
import Cert876
import Cert884
import Cert892
import Cert900
import Cert908
import Cert916
import Cert924
import Cert932
import Cert940
import Cert948
import Cert956
import Cert964
import Cert972
import Cert980
import Cert988
import Cert996
import Cert1004
import Cert1012
import Cert1020
import Cert1028
import Cert1036
import Cert1044
import Cert1052
import Cert1060
import Cert1076
import Cert1092
import Cert1108
import Cert1120
import Cert1168
import Cert1216
import Cert1264
import Cert1300
import Cert1396
import Cert1492
import Cert1588
import Cert1684
import Cert1700
import Cert1892
import Cert2084
import Cert2276
import Cert2468
import Cert2660
import Cert2852
import Cert3044
import Cert3236
import Cert3428
import Cert3620
set_option maxRecDepth 100000
set_option exponentiation.threshold 2000
namespace Cubefree
open _root_.Cubefree.Compact
private theorem middle : Segment 764 3752 :=
  (join (join (join (join (join (segment_of_check (by decide) (by decide) check764)
      (join (segment_of_check (by decide) (by decide) check772)
      (segment_of_check (by decide) (by decide) check780)))
      (join (join (segment_of_check (by decide) (by decide) check788)
      (segment_of_check (by decide) (by decide) check796))
      (join (segment_of_check (by decide) (by decide) check804)
      (segment_of_check (by decide) (by decide) check812))))
      (join (join (join (segment_of_check (by decide) (by decide) check820)
      (segment_of_check (by decide) (by decide) check828))
      (join (segment_of_check (by decide) (by decide) check836)
      (segment_of_check (by decide) (by decide) check844)))
      (join (join (segment_of_check (by decide) (by decide) check852)
      (segment_of_check (by decide) (by decide) check860))
      (join (segment_of_check (by decide) (by decide) check868)
      (segment_of_check (by decide) (by decide) check876)))))
      (join (join (join (segment_of_check (by decide) (by decide) check884)
      (join (segment_of_check (by decide) (by decide) check892)
      (segment_of_check (by decide) (by decide) check900)))
      (join (join (segment_of_check (by decide) (by decide) check908)
      (segment_of_check (by decide) (by decide) check916))
      (join (segment_of_check (by decide) (by decide) check924)
      (segment_of_check (by decide) (by decide) check932))))
      (join (join (join (segment_of_check (by decide) (by decide) check940)
      (segment_of_check (by decide) (by decide) check948))
      (join (segment_of_check (by decide) (by decide) check956)
      (segment_of_check (by decide) (by decide) check964)))
      (join (join (segment_of_check (by decide) (by decide) check972)
      (segment_of_check (by decide) (by decide) check980))
      (join (segment_of_check (by decide) (by decide) check988)
      (segment_of_check (by decide) (by decide) check996))))))
      (join (join (join (join (segment_of_check (by decide) (by decide) check1004)
      (join (segment_of_check (by decide) (by decide) check1012)
      (segment_of_check (by decide) (by decide) check1020)))
      (join (join (segment_of_check (by decide) (by decide) check1028)
      (segment_of_check (by decide) (by decide) check1036))
      (join (segment_of_check (by decide) (by decide) check1044)
      (segment_of_check (by decide) (by decide) check1052))))
      (join (join (join (segment_of_check (by decide) (by decide) check1060)
      (segment_of_check (by decide) (by decide) check1076))
      (join (segment_of_check (by decide) (by decide) check1092)
      (segment_of_check (by decide) (by decide) check1108)))
      (join (join (segment_of_check (by decide) (by decide) check1120)
      (segment_of_check (by decide) (by decide) check1168))
      (join (segment_of_check (by decide) (by decide) check1216)
      (segment_of_check (by decide) (by decide) check1264)))))
      (join (join (join (join (segment_of_check (by decide) (by decide) check1300)
      (segment_of_check (by decide) (by decide) check1396))
      (join (segment_of_check (by decide) (by decide) check1492)
      (segment_of_check (by decide) (by decide) check1588)))
      (join (join (segment_of_check (by decide) (by decide) check1684)
      (segment_of_check (by decide) (by decide) check1700))
      (join (segment_of_check (by decide) (by decide) check1892)
      (segment_of_check (by decide) (by decide) check2084))))
      (join (join (join (segment_of_check (by decide) (by decide) check2276)
      (segment_of_check (by decide) (by decide) check2468))
      (join (segment_of_check (by decide) (by decide) check2660)
      (segment_of_check (by decide) (by decide) check2852)))
      (join (join (segment_of_check (by decide) (by decide) check3044)
      (segment_of_check (by decide) (by decide) check3236))
      (join (segment_of_check (by decide) (by decide) check3428)
      (segment_of_check (by decide) (by decide) check3620)))))))

theorem good_all {x C : ℝ} (hx : 2 ≤ x) (hc : optimal ≤ C) : Good C x := by
  by_cases low : x ≤ (2:ℝ)^191
  · exact good_through_pow191 hx low hc
  by_cases large : 650 ≤ Real.log x
  · exact large_at_optimal hx large hc
  have up : x ≤ (2:ℝ)^938 := by
    apply (Real.log_le_log_iff (by linarith) (by positivity)).mp
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [lt_of_not_ge large,Real.log_two_gt_d9]
  have A : edge 764=2^191 := by decide
  have B : edge 3752=2^938 := by decide
  apply middle (x:=x) (C:=C) _ _ hc
  · rw [A,Nat.cast_pow,Nat.cast_ofNat]; exact (lt_of_not_ge low).le
  · rw [B,Nat.cast_pow,Nat.cast_ofNat]; exact up

theorem optimal_all_iff (C : ℝ) : (∀ x : ℝ, 2 ≤ x → Good C x) ↔ optimal ≤ C :=
  ⟨fun H => necessary (H 2 le_rfl),fun hc _ hx => good_all hx hc⟩

theorem cubefree_short_interval_iff (C : ℝ) :
    (∀ x : ℝ, 2 ≤ x → ∃ n : ℕ, (∀ p : ℕ, p.Prime → ¬p^3 ∣ n) ∧
      x < n ∧ (n:ℝ) ≤ x+C*(x^(1/7:ℝ)*Real.log x)) ↔
      1/((2:ℝ)^(1/7:ℝ)*Real.log 2) ≤ C := optimal_all_iff C
end Cubefree

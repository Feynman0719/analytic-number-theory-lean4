import TailCases
import Extra1x288
import Extra1x304
import Extra1x320
import Extra1x352
import Extra1x400
import Extra2x973
import Extra2x981
import Extra2x989
import Extra2x1005
import Extra2x1021
import Extra2x1037
import Extra2x1069
import Extra2x1101
import Extra2x1133
import Extra2x1165
import Extra2x1200
import Extra2x1240
import Extra2x1280
import Extra2x1328
import Extra2x1380
import Extra2x1444
import Extra2x1516
import ExtraGlue
set_option maxRecDepth 100000
set_option exponentiation.threshold 10000
namespace Cubefree.Improved
private theorem finish1 (march : goodRow 9216 13856 1 200) {x : ℝ} (hx : 0<x) (ht : 200≤Real.log x) :
    Good 1 x := by
  by_cases large : 300≤Real.log x
  · exact one_above_300 hx large
  have L : X 9216=2^288 := by decide
  have U : X 13856=2^433 := by decide
  have low : (X 9216:ℝ)≤x := by
    rw [L,Nat.cast_pow,Nat.cast_ofNat]
    apply (Real.log_le_log_iff (by positivity) hx).mp
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [ht,Real.log_two_lt_d9]
  have high : x≤(X 13856:ℝ) := by
    rw [U,Nat.cast_pow,Nat.cast_ofNat]
    apply (Real.log_le_log_iff hx (by positivity)).mp
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [lt_of_not_ge large,Real.log_two_gt_d9]
  simpa using march x low high ht
private theorem finish2 (march : goodRow 31136 50816 2 675) {x : ℝ} (hx : 0<x) (ht : 675≤Real.log x) :
    Good (1/2) x := by
  by_cases large : 1100≤Real.log x
  · exact half_above_1100 hx large
  have L : X 31136=2^973 := by decide
  have U : X 50816=2^1588 := by decide
  have low : (X 31136:ℝ)≤x := by
    rw [L,Nat.cast_pow,Nat.cast_ofNat]
    apply (Real.log_le_log_iff (by positivity) hx).mp
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [ht,Real.log_two_lt_d9]
  have high : x≤(X 50816:ℝ) := by
    rw [U,Nat.cast_pow,Nat.cast_ofNat]
    apply (Real.log_le_log_iff hx (by positivity)).mp
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [lt_of_not_ge large,Real.log_two_gt_d9]
  simpa using march x low high ht
private theorem march1 : goodRow 9216 13856 1 200 :=
  (extra_join (extra_join checked1x288 checked1x304) (extra_join checked1x320 (extra_join checked1x352 checked1x400)))
private theorem march2 : goodRow 31136 50816 2 675 :=
  (extra_join (extra_join (extra_join (extra_join checked2x973 checked2x981) (extra_join checked2x989 checked2x1005)) (extra_join (extra_join checked2x1021 checked2x1037) (extra_join checked2x1069 checked2x1101))) (extra_join (extra_join (extra_join checked2x1133 checked2x1165) (extra_join checked2x1200 checked2x1240)) (extra_join (extra_join checked2x1280 checked2x1328) (extra_join checked2x1380 (extra_join checked2x1444 checked2x1516)))))
theorem one_from_200 {x : ℝ} (hx : 0<x) (ht : 200≤Real.log x) : Good 1 x := finish1 march1 hx ht
theorem half_from_675 {x : ℝ} (hx : 0<x) (ht : 675≤Real.log x) : Good (1/2) x := finish2 march2 hx ht
end Cubefree.Improved

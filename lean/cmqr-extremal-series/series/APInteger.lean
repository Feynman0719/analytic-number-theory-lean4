import APSegment0
import APSegment1
import APSegment2
import APSegment3
import APSegment4
import APSegment5
import APSegment6
open SplineGap Real
noncomputable section
namespace CMQR.APInteger
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def areaBound : ℚ := amt0+amt1+amt2+amt3+amt4+amt5+amt6
theorem reflectedArea : zPositive ints ≤ (areaBound:ℝ) := by
  rw [Segment.whole]
  rw [Segment.join ints 0 (47158361/2147483648) 1]
  rw [Segment.join ints (47158361/2147483648) (115586237/1073741824) 1]
  rw [Segment.join ints (115586237/1073741824) (1064235785/4294967296) 1]
  rw [Segment.join ints (1064235785/4294967296) (1554895891/4294967296) 1]
  rw [Segment.join ints (1554895891/4294967296) (979914229/2147483648) 1]
  rw [Segment.join ints (979914229/2147483648) (97373483/134217728) 1]
  unfold areaBound
  push_cast
  linarith only [segment0,segment1,segment2,segment3,segment4,segment5,segment6]
theorem matchArea : positiveArea w = zPositive ints / common := by
  apply areaScaled (q:=ints) (by decide +kernel)
  have eq : w=ints.map (fun i : ℤ => (i:ℚ)/common) := by decide +kernel
  rw [eq]
  have hh (p : List ℤ) (x : ℝ) : peval (p.map (fun i : ℤ => (i:ℚ)/common)) x = zval p x / common := by
    induction p with
    | nil => simp [zval,peval]
    | cons i p ih =>
      simp only [List.map_cons,peval,zval,Rat.cast_div,Rat.cast_intCast,ih]
      ring
  exact hh ints
theorem lower : (L:ℝ) ≤ C k := by
  apply fromCertificate h p k a c T U L (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) expand (by decide +kernel) _ (by decide +kernel) rfl
  apply (costBound p a c (by decide +kernel) (by decide +kernel)).trans
  rw [←majorCheck]
  rw [matchArea]
  have bound := div_le_div_of_nonneg_right reflectedArea (show 0≤(common:ℝ) by norm_num [common])
  apply (mul_le_mul_of_nonneg_left bound (by norm_num [a,c])).trans
  have h := (Rat.cast_le (K:=ℝ)).2 (by decide +kernel : (c/a)*(areaBound/common)≤U)
  push_cast at h ⊢; exact h
theorem numerical : D (k:ℝ) < 886591000/1000000000 := by
  have hp : (0:ℝ)<L := by exact_mod_cast (by decide +kernel : 0<L)
  have hr : (1:ℝ) < (886591000/1000000000)*((L:ℝ)^2) := by
    have hh := (Rat.cast_lt (K := ℝ)).2 (by decide +kernel : (1:ℚ) < (886591000/1000000000)*L^2)
    push_cast at hh; exact hh
  have hc := hp.trans_le lower
  rw [D,inv_lt_iff_one_lt_mul₀ (sq_pos_of_pos hc)]
  nlinarith [sq_nonneg (C k-L),mul_nonneg hp.le (sub_nonneg.mpr lower)]
end CMQR.APInteger

import ShapeBounds
import StairTransformCheck
open SplineGap
noncomputable section
namespace CMQR.Staircase
set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
def base : ℤ := 2^1024
theorem gapIdentity (x : ℝ) : zval (gap aa bb) x = zval gg x := by
  apply packEquality (gap aa bb) gg base _ _ x
  · apply lt_of_le_of_lt (Nat.add_le_add_right (gapMass aa bb) _)
    decide +kernel
  · have eq : pack frontGap base + (-4*(1680*40840709)^2)*
        (pack aa base*pack aa base+pack bb base*pack bb base+
         (2-4*base)*(pack aa base*pack bb base))=pack gg base := by decide +kernel
    change zval (zadd frontGap (zmulC _ (normPoly aa bb))) _=_
    rw [zaddSpec,zmulCSpec,normPoly,zaddSpec,zaddSpec,zmulSpec,zmulSpec,zmulSpec,zmulSpec]
    simp only [zval,Int.cast_ofNat,Int.cast_neg,mul_zero,add_zero]
    simp only [packAt]
    push_cast
    have hh := congrArg (fun n : ℤ => (n:ℝ)) eq
    push_cast at hh
    linarith only [hh]
end CMQR.Staircase

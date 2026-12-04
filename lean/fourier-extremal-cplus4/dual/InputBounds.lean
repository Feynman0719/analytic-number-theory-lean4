import LookupBound
import RationalWindow
import AmplitudeInterval
open Real
noncomputable section
namespace SplineGap.Dual.Witness
theorem ampIntervalBound {a d q h m t p s e : ℤ} (hq : 0<q) (hh : 0<h)
    (hm : 0<m) (ht : 0<t) (hp : 0<p) (he : 0≤e) (hs : e<s)
    {u v : ℝ} (hu : (p:ℝ)*m/t≤u ∧ u≤((p:ℝ)+1)*m/t)
    (hv : ((s:ℝ)-e)/q≤v ∧ v≤((s:ℝ)+e)/q)
    (hl : |a*h*(t*(s+e))^2-q*d*(p*m*q)^2| *10^10 ≤ q*h*(t*(s+e))^2)
    (hh' : |a*h*(t*(s-e))^2-q*d*((p+1)*m*q)^2| *10^10 ≤ q*h*(t*(s-e))^2) :
    |(a:ℝ)/q-(d:ℝ)/h*(u/v)^2|≤1/10^10 := by
  have qpos : (0:ℝ)<q := by exact_mod_cast hq
  have tpos : (0:ℝ)<t := by exact_mod_cast ht
  have ps : (0:ℝ)<p := by exact_mod_cast hp
  have ms : (0:ℝ)<m := by exact_mod_cast hm
  have plus : 0<s+e := by omega
  have minus : 0<s-e := by omega
  have pp : (0:ℝ)<(s:ℝ)+e := by exact_mod_cast plus
  have mm : (0:ℝ)<(s:ℝ)-e := by exact_mod_cast minus
  have rewriteRatio (x y : ℝ) (hy : y≠0) :
      (x*(m:ℝ)/t)/(y/q)=(x*m*q)/((t:ℝ)*y) := by field_simp
  apply intervalProductError (positiveRatioInterval (by positivity) (div_pos mm qpos) hu hv)
  · have z := quotientError hq hh (mul_pos ht plus) (by norm_num : (0:ℤ)<10^10) hl
    push_cast at z
    rw [rewriteRatio _ _ pp.ne']
    norm_num only [show (10:ℝ)^10=10000000000 by norm_num]
    exact z
  · have z := quotientError hq hh (mul_pos ht minus) (by norm_num : (0:ℤ)<10^10) hh'
    push_cast at z
    rw [rewriteRatio _ _ mm.ne']
    norm_num only [show (10:ℝ)^10=10000000000 by norm_num]
    exact z
end SplineGap.Dual.Witness

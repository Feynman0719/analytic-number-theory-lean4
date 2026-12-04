import Homogeneous
import Reflect
open Real Set MeasureTheory
noncomputable section
set_option exponentiation.threshold 1024
set_option maxRecDepth 20000
namespace SplineGap
def patch (j : ℕ) (p : List ℤ) := zcomp [(j:ℤ),1] (zscaleVar 48 328 p)
theorem patchSpec (j : ℕ) (p : List ℤ) (h : p.length≤329) (v : ℝ) :
    zval (patch j p) v = 48^328 * zval p ((j+v)/48) := by
  simp [patch,zcompSpec,zscaleSpec p 48 328 (by decide) h,zval]

def sNorm : ℤ := 6227020800 * 10^15
def precisionZ : ℤ := 10^46
def residual (j : ℕ) (num den approx : List ℤ) :=
  zadd (zmulC precisionZ (patch j num)) (zmulC (-sNorm) (zmul approx (patch j den)))

theorem patchApprox (j : ℕ) (num den approx : List ℤ) (f : ℝ → ℝ)
    (hnum : num.length≤329) (hden : den.length≤329)
    (form : ∀ u, f u = zval num u / ((sNorm:ℝ) * zval den u))
    (denForm : ∀ u, zval den u = (1+u^2)^164)
    (err : (zabsSum (residual j num den approx):ℤ) * 10^33 ≤
      precisionZ*sNorm*(48^2+(j:ℤ)^2)^164)
    {v : ℝ} (hv : 0≤v) (hv' : v≤1) :
    |f ((j+v)/48) - zval approx v / (precisionZ:ℝ)| ≤ 1/10^33 := by
  let u : ℝ := (j+v)/48
  let H : ℝ := 48^328*zval den u
  have hH : H = (48^2 + ((j:ℝ)+v)^2)^164 := by
    dsimp [H,u]
    rw [denForm,show (328:ℕ)=2*164 by decide,pow_mul,←mul_pow]
    congr 1
    ring
  have hpos : 0 < H := by rw [hH]; positivity
  have hbound : (48^2 + (j:ℝ)^2)^164 ≤ H := by
    rw [hH]
    apply pow_le_pow_left₀ (by positivity)
    exact add_le_add_right (pow_le_pow_left₀ (Nat.cast_nonneg j) (le_add_of_nonneg_right hv) 2) _
  have hr := zvalBound (residual j num den approx) hv hv'
  rw [residual,zaddSpec,zmulCSpec,zmulCSpec,zmulSpec,patchSpec _ _ hnum,patchSpec _ _ hden] at hr
  change |(precisionZ:ℝ)*(48^328*zval num u) + ((-sNorm:ℤ):ℝ)*(zval approx v*H)| ≤ _ at hr
  have hs : (0:ℝ)<sNorm := by norm_num [sNorm]
  have hp : (0:ℝ)<precisionZ := by norm_num [precisionZ]
  have he : ((zabsSum (residual j num den approx)):ℝ)*10^33 ≤
      (precisionZ:ℝ)*sNorm*(48^2+(j:ℝ)^2)^164 := by exact_mod_cast err
  have h₁ : ((zabsSum (residual j num den approx)):ℝ)*10^33 ≤ (precisionZ:ℝ)*sNorm*H :=
    he.trans (mul_le_mul_of_nonneg_left hbound (mul_nonneg hp.le hs.le))
  have e : (f u - zval approx v/(precisionZ:ℝ)) * ((precisionZ:ℝ)*sNorm*H) =
      (precisionZ:ℝ)*(48^328*zval num u) + ((-sNorm:ℤ):ℝ)*(zval approx v*H) := by
    rw [form]
    dsimp [H]
    push_cast
    have hn : 0 < zval den u := by rw [denForm]; positivity
    field_simp
    simp only [sub_eq_add_neg]
  have hB := mul_pos (mul_pos hp hs) hpos
  have hr2 := (mul_le_mul_of_nonneg_right hr (by norm_num : (0:ℝ)≤10^33)).trans h₁
  rw [←e,abs_mul,abs_of_pos hB,mul_right_comm _ _ (10^33:ℝ)] at hr2
  change |f u - zval approx v / (precisionZ:ℝ)| ≤ _
  exact (le_div_iff₀ (by norm_num : (0:ℝ)<10^33)).2 (by
    exact le_of_mul_le_mul_right (hr2.trans_eq (one_mul _).symm) hB)
end SplineGap

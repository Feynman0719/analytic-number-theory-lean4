import Chart
import Instance
open SplineGap MeasureTheory Real Set
noncomputable section
namespace CMQR
private theorem splitIntegral (p : List ℚ) :
    positiveArea p = (positiveArea (affine 0 (1/2) p) + positiveArea (affine (1/2) (1/2) p))/2 := by
  let f := fun x => max (peval p x) 0
  have hc : Continuous f := (pevalContinuous p).max continuous_const
  have hu (a : ℚ) : positiveArea (affine a (1/2) p) =
      2 * ∫ x in (a:ℝ)..a+1/2, f x := by
    unfold positiveArea
    simp_rw [affineSpec]
    change (∫ x in (0:ℝ)..1, f ((a:ℝ)+((1/2:ℚ):ℝ)*x)) = _
    simp only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    simp_rw [add_comm (a:ℝ)]
    rw [intervalIntegral.integral_comp_mul_add f (by norm_num : (1/2:ℝ)≠0)]
    norm_num
  rw [hu,hu]
  norm_num
  have he := intervalIntegral.integral_add_adjacent_intervals (μ := volume) (a := (0:ℝ)) (b := 1/2) (c := 1)
    (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  change (∫ x in (0:ℝ)..1, f x) = _
  linarith

def toRat (p : List ℤ) := p.map (fun i : ℤ => (i:ℚ))
def zPositive (p : List ℤ) := positiveArea (toRat p)
def halfZ (i : ℤ) : List ℤ → List ℤ × ℤ
  | [] => ([],1)
  | c::p => let (q,d) := halfZ i p
            (zadd [c*(2*d)] (linZ i 1 q),2*d)
theorem halfZSpec (i : ℤ) (p : List ℤ) (x : ℝ) :
    zval (halfZ i p).1 x = (halfZ i p).2 * zval p ((i+x)/2) ∧ 0<(halfZ i p).2 := by
  induction p with
  | nil => simp [halfZ,zval]
  | cons c p ih =>
    simp only [halfZ,zaddSpec,linZSpec,zval,mul_zero,add_zero,Int.cast_one,one_mul,Int.cast_mul,Int.cast_ofNat]
    exact ⟨by rw [ih.1]; ring,by omega⟩

theorem areaScaled {p : List ℚ} {q : List ℤ} {d : ℤ} (hd : 0<d)
    (eq : ∀ x : ℝ, peval p x = zval q x / d) : positiveArea p = zPositive q / d := by
  unfold zPositive positiveArea
  rw [←intervalIntegral.integral_div]
  apply intervalIntegral.integral_congr
  intro x _; dsimp only; rw [eq,zval_eq]; change max (_ / (d:ℝ)) 0 = max _ 0 / _
  rw [←max_div_div_right (by exact_mod_cast hd.le : (0:ℝ)≤d),zero_div]
  rfl

theorem zSplit (p : List ℤ) :
    zPositive p = (zPositive (halfZ 0 p).1 / (halfZ 0 p).2 +
      zPositive (halfZ 1 p).1 / (halfZ 1 p).2)/2 := by
  have one (i : ℤ) : positiveArea (affine ((i:ℚ)/2) (1/2) (toRat p)) =
      zPositive (halfZ i p).1 / (halfZ i p).2 := by
    apply areaScaled (halfZSpec i p 0).2; intro x
    rw [affineSpec,eq_div_iff (by exact_mod_cast (halfZSpec i p x).2.ne' : ((halfZ i p).2:ℝ)≠0)]
    push_cast
    rw [(halfZSpec i p x).1,zval_eq]
    change peval (toRat p) _ * _ = _ * peval (toRat p) _
    rw [show (i:ℝ)/2+1/2*x=(i+x)/2 by ring,mul_comm]
  have h0 := one 0
  have h1 := one 1
  norm_num only [Int.cast_zero,zero_div,Int.cast_one] at h0 h1
  rw [zPositive,splitIntegral,h0,h1]

def zCert (p : List ℤ) : ℕ → ℚ
  | 0 => certifyArea (toRat p) 0
  | n+1 => let r := rangeBox (toRat p)
           if 0≤r.1 ∨ r.2≤0 then certifyArea (toRat p) 0 else
             (zCert (halfZ 0 p).1 n / (halfZ 0 p).2 +
              zCert (halfZ 1 p).1 n / (halfZ 1 p).2)/2
theorem zCertSound (p : List ℤ) (n : ℕ) : zPositive p ≤ (zCert p n:ℝ) := by
  induction n generalizing p with
  | zero => exact certifySound 0 _
  | succ n ih =>
    rw [zCert]; split_ifs
    · exact certifySound 0 _
    · rw [zSplit]
      simp only [Rat.cast_div,Rat.cast_intCast,Rat.cast_add,Rat.cast_ofNat]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      apply add_le_add
      · exact div_le_div_of_nonneg_right (ih _) (by exact_mod_cast (halfZSpec 0 p 0).2.le)
      · exact div_le_div_of_nonneg_right (ih _) (by exact_mod_cast (halfZSpec 1 p 0).2.le)
end CMQR

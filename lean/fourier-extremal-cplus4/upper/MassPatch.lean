import RationalCheck
import IntegerArea
import GlobalPolys
open Real MeasureTheory Set
noncomputable section
set_option maxRecDepth 40000
namespace SplineGap

def patchMass (j : ℕ) (b : Bool) := ∫ v in (0:ℝ)..1, |fraction b ((j+v)/48)|
theorem fractionContinuous (b : Bool) : Continuous (fraction b) := by
  have hc : Continuous (coord b) := by
    have h : Continuous rationalNode := by unfold rationalNode; fun_prop (disch := intros; positivity)
    cases b
    · exact h
    · exact h.neg
  unfold fraction
  exact (massPolynomial.continuous.comp hc).mul (by fun_prop (disch := intros; positivity))

private theorem integralApprox (f : ℝ → ℝ) (hc : Continuous f) (a : List ℤ) {ε : ℝ}
    (he : ∀ x ∈ Set.Icc (0:ℝ) 1, |f x - zval a x / (precisionZ:ℝ)| ≤ ε) :
    let P := a.map (fun i : ℤ => (i:ℚ))
    let actual := ∫ x in (0:ℝ)..1, |f x|
    absArea P / (precisionZ:ℝ) - ε ≤ actual ∧ actual ≤ absArea P / (precisionZ:ℝ) + ε := by
  let ap := fun x => |zval a x/(precisionZ:ℝ)|
  have hc' : Continuous ap := by
    simp only [ap,zval_eq]
    exact ((pevalContinuous _).div_const _).abs
  have hp : 0<(precisionZ:ℝ) := by norm_num [precisionZ]
  have ea : (∫ x in (0:ℝ)..1, ap x) = absArea (a.map (fun i : ℤ => (i:ℚ)))/(precisionZ:ℝ) := by
    simp only [ap,zval_eq,abs_div,abs_of_pos hp,intervalIntegral.integral_div,absArea]
  constructor
  · rw [←ea,show ε = ∫ _ in (0:ℝ)..1, ε by simp,←intervalIntegral.integral_sub
      (hc'.intervalIntegrable _ _) intervalIntegrable_const]
    apply intervalIntegral.integral_mono_on (by norm_num) ((hc'.sub continuous_const).intervalIntegrable _ _) (hc.abs.intervalIntegrable _ _)
    intro x hx
    have hz := he x hx
    rw [abs_sub_comm] at hz
    have h := (abs_sub_abs_le_abs_sub (zval a x/(precisionZ:ℝ)) (f x)).trans hz
    dsimp [ap]
    linarith
  · rw [←ea,show ε = ∫ _ in (0:ℝ)..1, ε by simp,←intervalIntegral.integral_add
      (hc'.intervalIntegrable _ _) intervalIntegrable_const]
    apply intervalIntegral.integral_mono_on (by norm_num) (hc.abs.intervalIntegrable _ _) ((hc'.add continuous_const).intervalIntegrable _ _)
    intro x hx
    have h := (abs_sub_abs_le_abs_sub (f x) (zval a x/(precisionZ:ℝ))).trans (he x hx)
    dsimp [ap]
    linarith

def numOf (neg : Bool) := if neg then negativeNum else positiveNum
private theorem numSpec (b : Bool) (u : ℝ) :
    fraction b u = zval (numOf b) u / ((sNorm:ℝ) * zval commonDen u) := by
  cases b
  · simpa only [numOf,Bool.false_eq_true,not_false_eq_true,ite_false,ite_true,sNorm,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using positiveNumSpec u
  · simpa only [numOf,Bool.false_eq_true,not_false_eq_true,ite_false,ite_true,sNorm,Int.cast_mul,Int.cast_pow,Int.cast_ofNat] using negativeNumSpec u
private theorem denSpec (u : ℝ) : zval commonDen u = (1+u^2)^164 := by
  have h : zequal commonDen (zpwr bottomZ 164) = true := by decide +kernel
  rw [zequalSpec h u,zpwrSpec]
  congr 1
  simp [bottomZ,zval]; ring

private theorem patchCheckOfBounds (j : ℕ) (b : Bool) (a : List ℤ) (lo hi : ℚ)
    (err : (zabsSum (residual j (numOf b) commonDen a):ℤ)*10^33 ≤
      precisionZ*sNorm*(48^2+(j:ℤ)^2)^164)
    (upper : absArea (a.map (fun i : ℤ => (i:ℚ))) ≤ ((hi * precisionZ : ℚ) : ℝ))
    (lower : ((lo * precisionZ : ℚ) : ℝ) ≤ absArea (a.map (fun i : ℤ => (i:ℚ)))) :
    (lo:ℝ)-1/10^33 ≤ patchMass j b ∧ patchMass j b ≤ (hi:ℝ)+1/10^33 := by
  have hp : (0:ℝ)<precisionZ := by norm_num [precisionZ]
  have he := integralApprox (fun v : ℝ => fraction b ((j+v)/48))
    ((fractionContinuous b).comp ((continuous_const.add continuous_id).div_const _)) a
    (ε := 1/10^33) (fun v hv => patchApprox j _ _ a (fraction b)
      (by cases b <;> decide +kernel) (by decide +kernel) (numSpec b) denSpec err hv.1 hv.2)
  push_cast at upper lower
  obtain ⟨hl,hu⟩ := he
  constructor
  · exact (sub_le_sub_right ((le_div_iff₀ hp).2 lower) _).trans hl
  · exact hu.trans (add_le_add_left ((div_le_iff₀ hp).2 upper) _)

theorem patchCheck (j : ℕ) (b : Bool) (a : List ℤ) (lo hi : ℚ)
    (err : (zabsSum (residual j (numOf b) commonDen a):ℤ)*10^33 ≤
      precisionZ*sNorm*(48^2+(j:ℤ)^2)^164)
    (upper : 2*certifyArea (a.map (fun i : ℤ => (i:ℚ))) 33 - qArea (a.map (fun i : ℤ => (i:ℚ))) 0 ≤ hi*precisionZ)
    (lower : lo*precisionZ ≤ absFloor (a.map (fun i : ℤ => (i:ℚ))) 12) :
    (lo:ℝ)-1/10^33 ≤ patchMass j b ∧ patchMass j b ≤ (hi:ℝ)+1/10^33 :=
  patchCheckOfBounds j b a lo hi err
    ((absUpper _ 33).trans (by exact_mod_cast upper))
    ((by exact_mod_cast lower :
      ((lo * precisionZ : ℚ) : ℝ) ≤ (absFloor (a.map (fun i : ℤ => (i:ℚ))) 12 : ℝ)).trans (floorSound _ _))

theorem integerPatchCheck (j : ℕ) (b : Bool) (a : List ℤ) (lo hi : ℚ)
    (err : (zabsSum (residual j (numOf b) commonDen a):ℤ)*10^33 ≤
      precisionZ*sNorm*(48^2+(j:ℤ)^2)^164)
    (upper : (integerAreaBounds a 33).2 ≤ hi * precisionZ)
    (lower : lo * precisionZ ≤ (integerAreaBounds a 12).1) :
    (lo:ℝ)-1/10^33 ≤ patchMass j b ∧ patchMass j b ≤ (hi:ℝ)+1/10^33 :=
  patchCheckOfBounds j b a lo hi err
    ((integerAreaBounds_sound a 33).2.trans (by exact_mod_cast upper))
    ((by exact_mod_cast lower :
      ((lo * precisionZ : ℚ) : ℝ) ≤ ((integerAreaBounds a 12).1 : ℝ)).trans
        (integerAreaBounds_sound a 12).1)

end SplineGap

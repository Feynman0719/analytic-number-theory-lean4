import WitnessData
import LookupBound
import RationalWindow
open Real
noncomputable section
namespace SplineGap.Dual.Witness
attribute [local irreducible] phaseAt realNum
theorem envelopeData (ph : ∀ i<262144,phaseCheck i=true) (j : ℕ) (h : finalCheck j=true) :
    S (((j-1:ℕ):ℝ)/(2*32768)) ≤ (envNum (j-1):ℝ)/envDen (j-1) ∧
      ((envNum (j-1):ℝ)/envDen (j-1))*(|(realNum j:ℝ)/scaledMass|+1/10^7)<6250/5319 := by
  let k := j-1
  have hc := of_decide_eq_true h
  have den : 0<envDen k := by
    unfold envDen
    split_ifs with hz
    · decide
    · have hk : (0:ℤ)<(k:ℤ) := by omega
      unfold denominator plo
      positivity
  refine ⟨?_,?_⟩
  · by_cases hz : k=0
    · change S ((k:ℝ)/(2*32768))≤(envNum k:ℝ)/envDen k
      simp [hz,S,envNum,envDen]
    · let m : ℤ := 2*k
      let s := (phaseAt m).2
      have qp : (0:ℝ)<denominator := by norm_num [denominator]
      have mp : (0:ℝ)<m := by exact_mod_cast (show 0<m by dsimp [m]; omega)
      have pp : (0:ℝ)<plo := by norm_num [plo]
      have tp : (0:ℝ)<tden := by norm_num [tden]
      have se := sineBracket ph m
      have pe : (plo:ℝ)/tden≤π/131072 := by norm_num [plo,tden]; linarith only [pi_gt_d20]
      have ht := mul_le_mul_of_nonneg_right pe mp.le
      have sp : 0≤s+errUnits := by
        have ha := hc.1
        change 0≤envNum k at ha
        rw [envNum,ite_eq_right hz] at ha
        exact nonneg_of_mul_nonneg_left ha (by norm_num [tden])
      have psp : (0:ℝ)≤(s:ℝ)/denominator+(errUnits:ℝ)/denominator := by
        rw [←add_div]; exact div_nonneg (by exact_mod_cast sp) qp.le
      have eqarg : π*((k:ℝ)/(2*32768))=π/(4*32768)*(m:ℝ) := by dsimp [m]; push_cast; ring
      have b := sincEnvelope (by positivity : 0<π/(4*32768)*(m:ℝ))
        (by positivity : 0<(plo:ℝ)/tden*m) (by norm_num only [show (4:ℝ)*32768=131072 by norm_num]; exact ht) se psp eqarg
      change sinc (π*((k:ℝ)/(2*32768)))≤(envNum k:ℝ)/envDen k
      apply b.trans_eq
      simp only [envNum,envDen,ite_eq_right hz,Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast]
      dsimp [m,s]
      push_cast
      field_simp
  · have e := quotientEnvelope den (by norm_num [scaledMass,denominator] : 0<scaledMass)
      (by norm_num : (0:ℤ)<10^7) hc.2
    norm_num only [Int.cast_pow,Int.cast_ofNat] at e
    rw [show (10:ℝ)^7=10000000 by norm_num]
    exact e
end SplineGap.Dual.Witness

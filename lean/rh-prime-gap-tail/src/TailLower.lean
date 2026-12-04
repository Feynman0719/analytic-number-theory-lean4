import TailGrid
import BoundDual
import TailDuality
open Real Set MeasureTheory
namespace PrimeTail
noncomputable section

def denominator : ℚ := Data.ratEval (((482626543:ℚ)/500000000)^2) Data.majorant
def lowerWitness : ℝ := ((Data.dualNumerator:ℝ)/1000)/(denominator:ℝ)

theorem full_lower (w : ℝ → ℝ) (hw : Admissible w) : lowerWitness ≤ J w := by
  let h := step dualA dualR
  have ha : 0 < dualA := by norm_num [dualA]
  have hr : 0 < dualR := by norm_num [dualR]
  have hr1 : dualR < 1 := by norm_num [dualR]
  have hh : 0 ≤ h := (step_pos ha hr hr1).le
  have nonneg (x : ℝ) : 0 ≤ w x := by
    apply le_trans _ (hw.2.2.1 x)
    exact Set.indicator_nonneg (fun _ _ => by norm_num) _
  have inner (x : ℝ) (hx : x ∈ Icc (-halfWidth) halfWidth) : 1 ≤ w x := by
    simpa [Set.indicator_of_mem hx] using hw.2.2.1 x
  have hsym (n : ℕ) : 0 ≤ sym w (n*h) := by
    unfold sym
    exact div_nonneg (add_nonneg (nonneg _) (nonneg _)) (by norm_num)
  have hone (n : ℕ) (_ : 0 ≤ n) (hn : n < 0+13) : 1 ≤ sym w (n*h) := by
    have hle : (n:ℝ) ≤ 12 := by exact_mod_cast (show n ≤ 12 by omega)
    have h1 := (mul_le_mul_of_nonneg_right hle hh).trans grid_dual_width
    have h0 := mul_nonneg (Nat.cast_nonneg n (α := ℝ)) hh
    unfold sym
    linarith [inner _ (show ↑n*h ∈ Icc (-halfWidth) halfWidth from ⟨by linarith,h1⟩),
      inner _ (show -(↑n*h) ∈ Icc (-halfWidth) halfWidth from ⟨by linarith,by linarith⟩)]
  have hmass : ∀ j ∈ Data.mass, 0 ≤ j := by decide +kernel
  have lower := weighted_lower Data.mass _ 0 13 hmass hsym hone
  have upper := dual_test hw ha (by norm_num [dualA]) h _ _ dual_spectrum
  have he (n : ℕ) : green dualA (n*h) = (((482626543:ℚ)/500000000)^2:ℚ)^n := by
    rw [grid_green ha hr hr1]
    norm_num [dualR]
  simp_rw [he] at upper
  rw [weighted_geometric] at upper
  simp only [pow_zero,one_mul] at upper
  have hv : (0:ℝ) < denominator := (Rat.cast_pos (K := ℝ)).mpr Data.dual_den_positive
  apply (div_le_iff₀ hv).mpr
  have hm := lower.trans upper
  change _ ≤ J w/(2*dualA)*(denominator:ℝ) at hm
  calc
    _ = (((Data.mass.take 13).sum:ℤ):ℝ)*(2*dualA) := by
      rw [Data.dualNumerator,Int.cast_mul]
      unfold dualA
      norm_num1
      ring
    _ ≤ (J w/(2*dualA)*(denominator:ℝ))*(2*dualA) :=
      mul_le_mul_of_nonneg_right hm (by positivity)
    _ = _ := by field_simp


theorem lowerWitness_strict : 7.402109216 < lowerWitness := by
  have hv : (0:ℝ) < denominator := (Rat.cast_pos (K := ℝ)).mpr Data.dual_den_positive
  apply (lt_div_iff₀ hv).mpr
  have hh := (Rat.cast_lt (K := ℝ)).mpr Data.dual_ratio_strict
  simp only [Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_intCast] at hh
  unfold denominator
  convert hh using 1; norm_num
end
end PrimeTail

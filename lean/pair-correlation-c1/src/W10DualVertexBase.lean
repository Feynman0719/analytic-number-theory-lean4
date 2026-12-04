module

public import W10DualTentTransform
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

namespace W10DualVertex
open MeasureTheory Real Set
open scoped ENNReal
noncomputable section

def tent (d x : ℝ) := max 0 (1 - |x|/d)

def base (a v d : ℝ) := ENNReal.ofReal a • Measure.dirac (0:ℝ) +
  volume.withDensity (fun x : ℝ => ENNReal.ofReal (v*tent d x))

theorem off (d : ℝ) (hd : 0 < d) (x : ℝ) (hx : x ∉ Ioc (-d) d) : tent d x = 0 := by
  apply max_eq_left
  apply sub_nonpos.mpr
  apply (le_div_iff₀ hd).mpr
  by_cases H : x ≤ -d
  · rw [abs_of_nonpos (by linarith)]
    linarith
  · have h : d < x := by by_contra! h; exact hx ⟨by linarith,h⟩
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem tent_int (v d : ℝ) (hd : 0 < d) : Integrable (fun x : ℝ => v*tent d x) := by
  have F : Continuous (fun x : ℝ => v*tent d x) := by dsimp [tent]; fun_prop
  apply F.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro (K:=Icc (-d) d) isCompact_Icc
  intro x hx
  rw [off d hd x (fun h => hx (Ioc_subset_Icc_self h)), mul_zero]

theorem finite_base (a v d : ℝ) (hd : 0 < d) : IsFiniteMeasure (base a v d) := by
  unfold base
  have : IsFiniteMeasure (ENNReal.ofReal a • Measure.dirac (0:ℝ)) :=
    (Measure.dirac (0:ℝ)).smul_finite ENNReal.ofReal_ne_top
  have := isFiniteMeasure_withDensity_ofReal (tent_int v d hd).hasFiniteIntegral
  infer_instance

end
end W10DualVertex

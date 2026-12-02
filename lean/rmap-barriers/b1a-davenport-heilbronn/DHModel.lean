import Mathlib.NumberTheory.LSeries.ZMod
import Mathlib.Tactic

noncomputable section
open Complex Real
namespace RMap
def phi : ℝ := (1 + Real.sqrt 5)/2
def slope (e : ℝ) := e * Real.sqrt (1 + phi^2) - phi
def coeff (k : ℝ) (j : ZMod 5) : ℂ :=
  if j = 1 then 1 else if j = 2 then k else if j = 3 then -↑k else if j = 4 then -1 else 0
theorem oddCoeff (k : ℝ) : Function.Odd (coeff k) := by
  intro j
  fin_cases j
  · change (0:ℂ) = -0; simp
  · rfl
  · rfl
  · change (k:ℂ) = - -↑k; simp
  · change (1:ℂ) = - -1; simp
def f (k : ℝ) := ZMod.LFunction (coeff k)
def xi (k : ℝ) (s : ℂ) := (5:ℂ)^(s/2) * ZMod.completedLFunction (coeff k) s
theorem entire (k : ℝ) : Differentiable ℂ (xi k) := by
  apply Differentiable.mul
  · exact (differentiable_id.div_const (2:ℂ)).const_cpow (.inl (by norm_num))
  · exact ZMod.differentiable_completedLFunction (oddCoeff k).map_zero (oddCoeff k).sum_eq_zero
theorem reciprocal : slope (-1) * slope 1 = -1 := by
  unfold slope
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + phi^2 by positivity)]
end RMap

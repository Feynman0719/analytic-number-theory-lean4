import ClassDerivative
import DiscriminantPrimitive

open NumberField Complex Real KroneckerClass
open scoped UpperHalfPlane
namespace ChowlaSelberg
noncomputable section
variable (d : ImaginaryDiscriminant)

/-- The CM points are identified by the partial zeta function of their labelled ideal class. -/
def RepresentsClasses (τ : d.classes → ℍ) : Prop :=
  ∀ c (s : ℝ), 1 < s → HasSum (fun I : ClassIdeals c ↦ (Ideal.absNorm I.val.val:ℝ)^(-s))
    (KroneckerLimit.epsteinZeta (τ c) s / ((d.unitCount:ℝ)*d.scale^s))

theorem chowla_selberg_log :
    ∃ τ : d.classes → ℍ, RepresentsClasses d τ ∧
      ∑ c, etaHeight (τ c) = -(d.classNumber:ℝ)/2*Real.log (4*π*rootLevel d) +
        (d.unitCount:ℝ)/4 * gammaSum d := by
  obtain ⟨τ,hτ,_,_,H⟩ := d.kronecker_class_limit
  refine ⟨τ,hτ,Complex.ofReal_injective ?_⟩
  have hh : (d.classNumber:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  have hw : (d.unitCount:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (unit_pos d).ne'
  have hr := (root_pos d).ne'
  have he := log_derivative_reflection d
  rw [logDeriv_apply,logDeriv_apply,deriv_L_zero,L_zero] at he
  rw [he] at H
  change _ = _ / 2 * (_ - (Real.log (2*rootLevel d):ℂ) - _) at H
  rw [Real.log_mul (by norm_num) hr,Real.log_mul (by norm_num) Real.pi_ne_zero] at H
  rw [show (4:ℝ)*π*rootLevel d = 2*(2*π)*rootLevel d by ring,Real.log_mul (by positivity) hr,
    Real.log_mul (by norm_num) (by positivity),Real.log_mul (by norm_num) Real.pi_ne_zero]
  push_cast at H ⊢
  rw [H]
  field_simp
  ring

def gammaProduct : ℝ := ∏ x : ZMod d.val.natAbs,
  (Real.Gamma ((x.val:ℝ)/d.val.natAbs)) ^ (d.character x).re

theorem exp_gammaSum : Real.exp (gammaSum d) = gammaProduct d := by
  classical
  unfold gammaSum gammaProduct
  rw [Real.exp_sum]
  apply Finset.prod_congr rfl
  intro x _
  by_cases h : x = 0
  · subst x
    simp [d.character.map_zero' (level_gt_one d).ne']
  · have hv : x.val ≠ 0 := fun e ↦ h (by rw [← ZMod.natCast_zmod_val x,e,Nat.cast_zero])
    have hN : 0 < d.val.natAbs := Nat.zero_lt_one.trans (level_gt_one d)
    rw [Real.rpow_def_of_pos (Real.Gamma_pos_of_pos (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv))
      (Nat.cast_pos.mpr hN))),mul_comm]

theorem chowla_selberg :
    ∃ τ : d.classes → ℍ, RepresentsClasses d τ ∧
      ∏ c, (Real.sqrt (τ c).im * ‖ModularForm.eta (τ c)‖^2) =
        (4*π*rootLevel d)^(-(d.classNumber:ℝ)/2) * (gammaProduct d)^((d.unitCount:ℝ)/4) := by
  obtain ⟨τ,hτ,H⟩ := chowla_selberg_log d
  refine ⟨τ,hτ,?_⟩
  have e := congrArg Real.exp H
  rw [Real.exp_sum,Real.exp_add] at e
  have t (c : d.classes) : Real.exp (etaHeight (τ c)) = _ := Real.exp_log
    (mul_pos (Real.sqrt_pos_of_pos (τ c).im_pos) (sq_pos_of_pos (norm_pos_iff.mpr (ModularForm.eta_ne_zero (τ c).2))))
  simp_rw [t] at e
  rw [← exp_gammaSum,← Real.exp_mul,Real.rpow_def_of_pos
    (mul_pos (by positivity) (root_pos d)),e]
  ring_nf
end
end ChowlaSelberg
#print axioms ChowlaSelberg.lerch_formula
#print axioms ChowlaSelberg.character_real
#print axioms ChowlaSelberg.character_odd
#print axioms ChowlaSelberg.character_primitive
#print axioms ChowlaSelberg.deriv_L_zero
#print axioms ChowlaSelberg.normalized_symmetry
#print axioms ChowlaSelberg.L_zero
#print axioms ChowlaSelberg.log_derivative_reflection
#print axioms ChowlaSelberg.chowla_selberg_log
#print axioms ChowlaSelberg.chowla_selberg

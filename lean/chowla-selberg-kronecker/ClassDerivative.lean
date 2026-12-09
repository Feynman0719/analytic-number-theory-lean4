import ClassSymmetry
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
open NumberField Complex Real Filter Set KroneckerClass
open scoped Topology
namespace ChowlaSelberg
noncomputable section
variable (d : ImaginaryDiscriminant)
theorem unit_pos : 0 < d.unitCount := by
  let : Finite (𝓞 d.FieldOf)ˣ := finite_units d.degree
  exact Nat.card_pos
theorem L_zero : d.character.LFunction 0 = 2*(d.classNumber:ℂ)/d.unitCount := by
  obtain ⟨_,_,_,hc,_⟩ := d.kronecker_class_limit
  have H := normalized_symmetry d 0
  have hg : Gammaℝ 2 = (π:ℂ)⁻¹ := by
    rw [Gammaℝ_def]; norm_num; exact cpow_neg_one _
  simp only [sub_zero,normalized,cpow_one,cpow_zero,one_mul] at H
  rw [completed_eq d (z := 0) (by norm_num),completed_eq d (z := 1) (by norm_num),
    zero_add,Gammaℝ_one,mul_one,show (1:ℂ)+1=2 by norm_num,hg,hc] at H
  rw [← H]
  change _ * (_ / (_ * ((rootLevel d/2:ℝ):ℂ)) * _) = _
  push_cast
  field_simp [show (rootLevel d:ℂ) ≠ 0 by exact_mod_cast (root_pos d).ne',
    show (π:ℂ) ≠ 0 by exact_mod_cast Real.pi_ne_zero]

theorem log_normalized (x : ℂ) (hx : 0 < (x+1).re) (hl : d.character.LFunction x ≠ 0) :
    logDeriv (normalized d) x = Complex.log (rootLevel d) - Complex.log π/2 +
      Complex.digamma ((x+1)/2)/2 + logDeriv d.character.LFunction x := by
  let a := fun z : ℂ ↦ (z+1)/2
  let b := fun z : ℂ ↦ (π:ℂ)^(-a z)
  let c := fun z : ℂ ↦ Complex.Gamma (a z)
  let r := fun z : ℂ ↦ (rootLevel d:ℂ)^z
  let L := d.character.LFunction
  have hp : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hr : (rootLevel d:ℂ) ≠ 0 := by exact_mod_cast (root_pos d).ne'
  have da : HasDerivAt a (1/2) x := ((hasDerivAt_id' x).add_const 1).div_const 2
  have ha : 0 < (a x).re := by simpa [a] using half_pos hx
  have hc (n : ℕ) : a x ≠ -(n:ℂ) := fun e ↦ by rw [e] at ha; simp only [neg_re,natCast_re] at ha; linarith [Nat.cast_nonneg (α := ℝ) n]
  have db := da.neg.const_cpow (c := (π:ℂ)) (.inl hp)
  have dc := (Complex.differentiableAt_Gamma _ hc).comp x da.differentiableAt
  have dr := (hasDerivAt_id' x).const_cpow (.inl hr)
  have dl := DirichletCharacter.differentiable_LFunction d.character_nonprincipal x
  have hb : b x ≠ 0 := cpow_ne_zero_iff.mpr (.inl hp)
  have hc' : c x ≠ 0 := Gamma_ne_zero hc
  have hr' : r x ≠ 0 := cpow_ne_zero_iff.mpr (.inl hr)
  have ev : normalized d =ᶠ[𝓝 x] (fun z ↦ r z * (b z*c z) * L z) := by
    have eo : ∀ᶠ z in 𝓝 x, 0 < (z+1).re :=
      (show Continuous (fun z : ℂ ↦ (z+1).re) by fun_prop).continuousAt.eventually (eventually_gt_nhds hx)
    filter_upwards [eo]
      with z hz
    rw [normalized,completed_eq d hz,Gammaℝ_def]; dsimp [L,r,a,b,c]; rw [neg_div]; ring
  rw [(logDeriv_congr_nhds ev).eq_of_nhds,
    logDeriv_fun_mul (f := fun z ↦ r z*(b z*c z)) (g := L) x (mul_ne_zero hr' (mul_ne_zero hb hc')) hl
      (dr.differentiableAt.mul (db.differentiableAt.mul dc)) dl,
    logDeriv_fun_mul (f := r) (g := fun z ↦ b z*c z) x hr' (mul_ne_zero hb hc') dr.differentiableAt (db.differentiableAt.mul dc),
    logDeriv_fun_mul (f := b) (g := c) x hb hc' db.differentiableAt dc]
  have B : logDeriv b x = -Complex.log π/2 := by
    rw [logDeriv_apply,show deriv b x = _ from db.deriv,div_eq_iff hb]
    dsimp [b]; ring
  rw [B,show logDeriv c x = _ from da.logDeriv_Gamma hc,
    show logDeriv r x = _ from congrFun (Complex.logDeriv_const_cpow hr) x]
  dsimp [a,L]; ring

theorem root_log : 2*Real.log (rootLevel d) = Real.log (d.val.natAbs:ℝ) := by
  rw [rootLevel,Real.log_sqrt (abs_nonneg _),Nat.cast_natAbs,Int.cast_abs]; ring

theorem log_derivative_reflection :
    logDeriv d.character.LFunction 1 = (eulerMascheroniConstant:ℂ) + (Real.log (2*π):ℂ) -
      (Real.log (d.val.natAbs:ℝ):ℂ) - logDeriv d.character.LFunction 0 := by
  have h0 : d.character.LFunction 0 ≠ 0 := by
    rw [L_zero]; exact div_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
      (Nat.cast_ne_zero.mpr (unit_pos d).ne')
  have h1 := d.character.LFunction_ne_zero_of_one_le_re (.inl d.character_nonprincipal) (s := 1) (by simp)
  have hz := congrFun (congrArg logDeriv (funext (normalized_symmetry d))) 0
  change logDeriv (normalized d ∘ fun z ↦ 1-z) 0 = _ at hz
  have hd := (hasDerivAt_id' (0:ℂ)).const_sub 1
  rw [logDeriv_comp ((normalized_diff d) _) hd.differentiableAt,hd.deriv] at hz
  simp only [sub_zero,mul_neg,mul_one] at hz
  rw [log_normalized d 1 (by norm_num) h1,log_normalized d 0 (by norm_num) h0,
    zero_add,show ((1:ℂ)+1)/2=1 by norm_num,Complex.digamma_one,Complex.digamma_one_half] at hz
  rw [← Complex.ofReal_log (root_pos d).le, ← Complex.ofReal_log Real.pi_pos.le,
    ← ofReal_ofNat (n := 2),← Complex.ofReal_log (by norm_num : (0:ℝ) ≤ 2)] at hz
  rw [← root_log d,Real.log_mul (by norm_num) Real.pi_ne_zero]
  push_cast
  push_cast at hz
  linear_combination -hz
end
end ChowlaSelberg

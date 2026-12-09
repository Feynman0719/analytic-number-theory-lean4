import EpsteinCompletion
import CharacterLerch

open NumberField Complex Real Filter Set KroneckerClass
open scoped Topology UpperHalfPlane
namespace ChowlaSelberg
noncomputable section
variable (d : ImaginaryDiscriminant)
def rootLevel := Real.sqrt |(d.val:ℝ)|
theorem root_pos : 0 < rootLevel d := Real.sqrt_pos_of_pos
  (abs_pos.mpr (Int.cast_ne_zero.mpr d.negative.ne))
def normalized (s : ℂ) := (rootLevel d:ℂ)^s * d.character.completedLFunction s
def zReg (s : ℂ) := s*(1-s)*completedRiemannZeta₀ s-1
theorem zReg_diff : Differentiable ℂ zReg :=
  ((differentiable_id.mul ((differentiable_const (1:ℂ)).sub differentiable_id)).mul
    differentiable_completedZeta₀).sub_const 1
theorem normalized_diff : Differentiable ℂ (normalized d) := by
  apply Differentiable.mul _ (DirichletCharacter.differentiable_completedLFunction d.character_nonprincipal)
  exact fun z ↦ (differentiableAt_id (x := z)).const_cpow (.inl (by exact_mod_cast (root_pos d).ne'))
theorem completed_eq {z : ℂ} (hz : 0 < (z+1).re) :
    d.character.completedLFunction z = d.character.LFunction z * Gammaℝ (z+1) := by
  have H := d.character.LFunction_eq_completed_div_gammaFactor z (.inr (level_gt_one d).ne')
  rw [(character_odd d).gammaFactor_def] at H
  exact ((eq_div_iff (Gammaℝ_ne_zero_of_re_pos hz)).mp H).symm
theorem normalized_symmetry (s : ℂ) : normalized d (1-s) = normalized d s := by
  classical
  obtain ⟨τ,_,he,_,_⟩ := d.kronecker_class_limit
  let w : ℂ := d.unitCount
  let : Finite (𝓞 d.FieldOf)ˣ := finite_units d.degree
  have hw : w ≠ 0 := by dsimp only [w,ImaginaryDiscriminant.unitCount]; exact_mod_cast (Nat.card_pos (α := (𝓞 d.FieldOf)ˣ)).ne'
  let f := fun z : ℂ ↦ ∑ c, Heat.reg (τ c) z
  let g := fun z : ℂ ↦ w/2*zReg z*normalized d z
  have hf : Differentiable ℂ f := Differentiable.fun_sum fun c _ ↦ Heat.reg_diff (τ c)
  have hg : Differentiable ℂ g := ((zReg_diff.const_mul _).mul (normalized_diff d))
  have key (x : ℝ) (hx : 1<x) : f x = g x := by
    have hx0 : (x:ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hx).ne'
    have hx1 : (1:ℂ)-(x:ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hx.ne
    have hz : zReg x = (x:ℂ)*(1-x)*(riemannZeta x*Gammaℝ x) := by
      rw [riemannZeta_def_of_ne_zero hx0,div_mul_cancel₀ _ (Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hx)),
        completedRiemannZeta_eq,zReg]
      field_simp; ring
    have hsc : 0 < d.scale := div_pos (root_pos d) (by norm_num)
    have E := he x hx
    rw [d.dedekind_factorization (by exact hx),ofReal_div,ofReal_mul,ofReal_cpow hsc.le] at E
    push_cast at E
    have denom : w*(d.scale:ℂ)^(x:ℂ) ≠ 0 := mul_ne_zero hw
      (Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast hsc.ne')))
    have HS := ((eq_div_iff denom).mp E).symm
    have hp : (π:ℂ)^(-(x:ℂ))*(d.scale:ℂ)^(x:ℂ) =
        (2*(π:ℂ))^(-(x:ℂ))*(rootLevel d:ℂ)^(x:ℂ) := by
      have e : π^(-x)*d.scale^x = (2*π)^(-x)*(rootLevel d)^x := by
        change π^(-x)*(rootLevel d/2)^x = _
        rw [Real.div_rpow (root_pos d).le (by norm_num),Real.rpow_neg Real.pi_pos.le,
          Real.rpow_neg (by positivity : 0 ≤ 2*π), Real.mul_rpow (by norm_num : (0:ℝ)≤2) Real.pi_pos.le]
        ring
      have e' := congrArg Complex.ofReal e
      simpa only [ofReal_mul,ofReal_cpow Real.pi_pos.le,ofReal_cpow hsc.le,
        ofReal_cpow (root_pos d).le,ofReal_cpow (by positivity : 0 ≤ 2*π),ofReal_ofNat,ofReal_neg] using e'
    dsimp only [f,g,normalized]
    simp_rw [Heat.reg_real _ hx]
    simp only [← mul_assoc, ← Finset.mul_sum]
    rw [HS,hz,completed_eq d (by simp; linarith)]
    have HG := Gammaℝ_mul_Gammaℝ_add_one (x:ℂ)
    rw [Gammaℂ_def] at HG
    linear_combination (norm := ring) (x:ℂ)*(1-x)*riemannZeta x*d.character.LFunction x*w*
      Complex.Gamma x*hp - (x:ℂ)*(1-x)*riemannZeta x*d.character.LFunction x*w/2*
      (rootLevel d:ℂ)^(x:ℂ)*HG
  have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    exact ⟨tendsto_nhdsWithin_of_tendsto_nhds continuous_ofReal.continuousAt,
      eventually_nhdsWithin_iff.mpr (.of_forall fun _ hx ↦ ofReal_ne_one.mpr (ne_of_gt hx))⟩
  have H := (hf.differentiableOn.analyticOnNhd isOpen_univ).eq_of_frequently_eq (hg.differentiableOn.analyticOnNhd isOpen_univ)
    (ht.frequently ((eventually_nhdsWithin_iff.mpr (.of_forall key)).frequently))
  have sym (z : ℂ) : g (1-z) = g z := by rw [← H]; simp only [f,Heat.reg_symm]
  have zz (z : ℂ) : zReg (1-z) = zReg z := by simp only [zReg,sub_sub_cancel,completedRiemannZeta₀_one_sub]; ring
  have ev : ∀ᶠ z in 𝓝 (0:ℂ), normalized d (1-z) = normalized d z := by
    filter_upwards [zReg_diff.continuous.continuousAt.eventually_ne (by norm_num [zReg] : zReg 0 ≠ 0)] with z hz
    have eq := sym z
    dsimp only [g] at eq
    rw [zz] at eq
    exact mul_left_cancel₀ (mul_ne_zero (div_ne_zero hw two_ne_zero) hz) eq
  exact congrFun (((normalized_diff d).comp ((differentiable_const (1:ℂ)).sub differentiable_id)).differentiableOn.analyticOnNhd isOpen_univ |>.eq_of_frequently_eq
    ((normalized_diff d).differentiableOn.analyticOnNhd isOpen_univ) ((ev.filter_mono nhdsWithin_le_nhds).frequently)) s
end
end ChowlaSelberg

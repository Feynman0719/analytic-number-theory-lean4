import LerchFormula
import KroneckerClassFormula

open Complex HurwitzZeta ZMod KroneckerClass
open scoped BigOperators
namespace ChowlaSelberg
noncomputable section
variable (d : ImaginaryDiscriminant)

theorem level_gt_one : 1 < d.val.natAbs := by
  have h := d.fundamental.emod_four_eq_zero_or_one
  have h' := Int.ofNat_natAbs_of_nonpos d.negative.le
  have := d.negative; omega

theorem character_odd : d.character.Odd :=
  (exists_discriminant_char d.val d.negative d.fundamental).choose_spec.1

theorem character_real (x : ZMod d.val.natAbs) :
    ((d.character x).re : ℂ) = d.character x := by
  have h (n : ℕ) (hn : n ≠ 0) : ((d.character n).re:ℂ) = d.character n := by
    induction n using Nat.recOnMul with
    | zero => contradiction
    | one => simp
    | prime p hp =>
      let : Fact p.Prime := ⟨hp⟩
      rw [d.character_prime]; simp
    | mul a b ia ib =>
      rw [Nat.cast_mul,map_mul,← ia (left_ne_zero_of_mul hn),← ib (right_ne_zero_of_mul hn)]; simp
  by_cases hx : x = 0
  · subst x
    have := d.character.map_zero' (by have := level_gt_one d; omega)
    simp [this]
  · simpa using h x.val (fun hv ↦ hx (by rw [← ZMod.natCast_zmod_val x,hv,Nat.cast_zero]))

def gammaSum (d : ImaginaryDiscriminant) : ℝ :=
  ∑ x : ZMod d.val.natAbs, (d.character x).re * Real.log (Real.Gamma ((x.val:ℝ)/d.val.natAbs))

theorem deriv_L_zero :
    deriv d.character.LFunction 0 =
      -(Real.log (d.val.natAbs:ℝ):ℂ) * d.character.LFunction 0 + (gammaSum d : ℂ) := by
  let N := d.val.natAbs
  let χ := d.character
  have hN : (0:ℝ) < N := by exact_mod_cast (level_gt_one d).trans' Nat.zero_lt_one
  have hχ0 : χ 0 = 0 := χ.map_zero' (by have := level_gt_one d; dsimp [N]; omega)
  let c : ℂ := ((Real.log (2*Real.pi)/2:ℝ):ℂ)
  have hx (x : ZMod N) :
      HasDerivAt (fun s ↦ χ x * hurwitzZeta (toAddCircle x) s)
        (χ x * ((Real.log (Real.Gamma ((x.val:ℝ)/N)):ℂ) - c)) 0 := by
    by_cases hz : x = 0
    · subst x; simpa [hχ0] using (hasDerivAt_const (0:ℂ) (0:ℂ))
    · have hv : x.val ≠ 0 := fun hv ↦ hz (by rw [← ZMod.natCast_zmod_val x,hv,Nat.cast_zero])
      have hr := lerch_formula (a := (x.val:ℝ)/N)
        ⟨div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hv)) hN,
          (div_le_one hN).mpr (by exact_mod_cast x.val_lt.le)⟩
      rw [toAddCircle_apply]
      apply ((differentiableAt_hurwitzZeta _ (by norm_num : (0:ℂ) ≠ 1)).hasDerivAt.const_mul _).congr_deriv
      rw [hr]; dsimp [c]; push_cast; rfl
  have h := (((hasDerivAt_id (0:ℂ)).neg.const_cpow (c := (N:ℂ)) (.inl (by exact_mod_cast hN.ne'))).mul
    (HasDerivAt.fun_sum (u := Finset.univ) (fun x _ ↦ hx x)))
  change deriv (fun s : ℂ ↦ (N:ℂ)^(-s)* ∑ x, χ x * hurwitzZeta (toAddCircle x) s) 0 = _
  rw [show deriv (fun s : ℂ ↦ (N:ℂ)^(-s)* ∑ x, χ x * hurwitzZeta (toAddCircle x) s) 0 = _ from h.deriv]
  simp only [Pi.neg_apply,id_eq,neg_zero,cpow_zero,one_mul,mul_neg,mul_one]
  simp_rw [mul_sub]
  rw [Finset.sum_sub_distrib,← Finset.sum_mul,show ∑ x, χ x = 0 from MulChar.sum_eq_zero_of_ne_one d.character_nonprincipal]
  have hr := Complex.ofReal_log hN.le
  push_cast at hr
  unfold gammaSum
  push_cast
  simp only [character_real d, zero_mul,sub_zero,DirichletCharacter.LFunction,ZMod.LFunction,
    neg_zero,cpow_zero,one_mul]
  rw [← hr]
end
end ChowlaSelberg

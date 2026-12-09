import CoordinateUnits
import FiniteShell
namespace GenusNine
open SiegelMass Space
noncomputable section
abbrev mixed : Space where
  M := E8.M × ℤ
  B := E8.B.compl₁₂ (LinearMap.fst ℤ _ _) (LinearMap.fst ℤ _ _) +
    (LinearMap.mul ℤ ℤ).compl₁₂ (LinearMap.snd ℤ _ _) (LinearMap.snd ℤ _ _)
  sym x y := congrArg₂ (· + ·) (E8.sym x.1 y.1) (mul_comm x.2 y.2)
theorem mixed_apply (x y : mixed.M) : mixed.B x y = E8.B x.1 y.1 + x.2*y.2 := rfl

theorem standard_pos (n : ℕ) (x : (standard n).M) (hx : x ≠ 0) : 0 < (standard n).B x x := by
  rw [standard_apply]
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by contrapose! hx; exact funext hx
  exact Finset.sum_pos' (fun _ _ ↦ mul_self_nonneg _) ⟨i,Finset.mem_univ _,mul_self_pos.mpr hi⟩

theorem mixed_pos (x : mixed.M) (hx : x ≠ 0) : 0 < mixed.B x x := by
  rw [mixed_apply]
  by_cases h : x.1 = 0
  · have h₂ : x.2 ≠ 0 := fun e ↦ hx (Prod.ext h e)
    simp [h,mul_self_pos.mpr h₂]
  · exact add_pos_of_pos_of_nonneg (E8_positive _ h) (mul_self_nonneg _)

def pole (b : Bool) : mixed.UnitVector :=
  ⟨(0,sign b), by rw [mixed_apply];simp⟩
theorem pole_onto (v : mixed.UnitVector) : ∃ b, pole b = v := by
  have hv := v.property
  rw [mixed_apply] at hv
  have x : v.val.1 = 0 := by
    by_contra h; have e := E8_min _ h; have z := mul_self_nonneg v.val.2; omega
  simp [x] at hv
  rcases mul_self_eq_one_iff.mp hv with hp|hm
  · exact ⟨false,Subtype.ext (Prod.ext x.symm hp.symm)⟩
  · exact ⟨true,Subtype.ext (Prod.ext x.symm hm.symm)⟩

def poles : Bool ≃ mixed.UnitVector := Equiv.ofBijective pole (by
  refine ⟨?_,pole_onto⟩
  intro a b h
  have e := congrArg (fun x : mixed.UnitVector ↦ x.val.2) h
  cases a <;> cases b <;> first | rfl | norm_num [pole,sign] at e)
theorem mixed_card : Nat.card mixed.UnitVector = 2 := by
  simp [← Nat.card_congr poles,Nat.card_eq_fintype_card]

def dropPole (b : Bool) : Iso (mixed.perp (pole b)) E8 := by
  have van (x : mixed.O (pole b)) : x.val.2 = 0 := by
    have h := x.property
    change E8.B 0 x.val.1 + sign b * x.val.2 = 0 at h
    simpa using h
  refine ⟨{ toFun := fun x ↦ x.val.1
            invFun := fun x ↦ ⟨(x,0),?_⟩
            left_inv := fun x ↦ Subtype.ext (Prod.ext rfl (van x).symm)
            right_inv := fun _ ↦ rfl
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl },?_⟩
  · change E8.B 0 _ + sign b * 0 = 0; simp
  · intro x y
    change E8.B x.val.1 y.val.1 = E8.B x.val.1 y.val.1 + x.val.2*y.val.2
    rw [van x,zero_mul,add_zero]

instance instStdUnit (n : ℕ) : Finite (standard n).UnitVector := Finite.of_equiv _ (axes n)
instance instMixedUnit : Finite mixed.UnitVector := Finite.of_equiv _ poles
instance instStdAut (n : ℕ) : Finite (standard n).aut :=
  finite_aut (standard n) (standard_pos n)
instance instMixedAut : Finite mixed.aut := finite_aut mixed mixed_pos
instance instE8Aut : Finite E8.aut := finite_aut E8 E8_positive
end
end GenusNine

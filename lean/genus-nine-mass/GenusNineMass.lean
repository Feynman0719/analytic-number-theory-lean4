import MixedLattice
namespace GenusNine
open SiegelMass Space
noncomputable section
def upper : Bool → Space | false => standard 9 | true => mixed
def lower : Bool → Space | false => standard 8 | true => E8
instance (b : Bool) : Finite (upper b).UnitVector := by cases b <;> unfold upper <;> infer_instance
instance (b : Bool) : Finite (upper b).aut := by cases b <;> unfold upper <;> infer_instance

private def onUnits {L K : Space} (e : Iso L K) : L.UnitVector ≃ K.UnitVector where
  toFun x := ⟨e.val x.val,(e.property _ _).trans x.property⟩
  invFun x := ⟨e.val.symm x.val,((inverse e).property _ _).trans x.property⟩
  left_inv x := Subtype.ext (e.val.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.val.apply_symm_apply x.val)

private theorem upper_count (b : Bool) : Nat.card (upper b).UnitVector = if b then 2 else 18 := by
  cases b
  · exact standard_card 9
  · exact mixed_card
private theorem lower_count (b : Bool) : Nat.card (lower b).UnitVector = if b then 0 else 16 := by
  cases b
  · exact standard_card 8
  · exact Nat.card_of_isEmpty (α := E8.UnitVector)

theorem upper_unique (i j : Bool) (h : Nonempty (Iso (upper i) (upper j))) : i = j := by
  have e := Nat.card_congr (onUnits h.some)
  rw [upper_count,upper_count] at e
  cases i <;> cases j <;> simp_all
theorem lower_unique (i j : Bool) (h : Nonempty (Iso (lower i) (lower j))) : i = j := by
  have e := Nat.card_congr (onUnits h.some)
  rw [lower_count,lower_count] at e
  cases i <;> cases j <;> simp_all

theorem closed (i : Bool) (v : (upper i).UnitVector) :
    ∃ k, Nonempty (Iso ((upper i).perp v) (lower k)) := by
  cases i
  · obtain ⟨j,b,rfl⟩ := axis_onto (n := 9) v
    exact ⟨false,⟨deleteAxis j b⟩⟩
  · obtain ⟨b,rfl⟩ := pole_onto v
    exact ⟨true,⟨dropPole b⟩⟩
theorem exhaust (k : Bool) :
    ∃ (i : Bool) (v : (upper i).UnitVector), Nonempty (Iso ((upper i).perp v) (lower k)) := by
  cases k
  · exact ⟨false,axis 0 false,⟨deleteAxis 0 false⟩⟩
  · exact ⟨true,pole false,⟨dropPole false⟩⟩

theorem genus_nine_mass_identity :
    18 / (Nat.card (standard 9).aut : ℚ) + 2 / (Nat.card mixed.aut : ℚ) =
    1 / (Nat.card (standard 8).aut : ℚ) + 1 / (Nat.card E8.aut : ℚ) := by
  have h := SiegelMass.classSum_card_norm_one_eq_mass upper lower upper_unique lower_unique closed exhaust
  simp only [Fintype.sum_bool,upper_count,Bool.false_eq_true,ite_false,ite_true,Nat.cast_ofNat] at h
  rw [add_comm (18 / _),add_comm (1 / (Nat.card (standard 8).aut : ℚ))]; exact h
end
end GenusNine

open Lean Elab Command in
run_cmd do
  let decl ← getConstInfo ``GenusNine.genus_nine_mass_identity
  unless (decl.value? true).any (fun proof ↦ proof.getUsedConstants.contains
      ``SiegelMass.classSum_card_norm_one_eq_mass) do
    throwError "Missing direct reference to the class mass theorem"
  if decl.type.isForall then throwError "Unexpected top-level binder"
  logInfo "Verified direct reference to SiegelMass.classSum_card_norm_one_eq_mass and zero binders"

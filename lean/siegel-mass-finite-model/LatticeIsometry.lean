import LatticeSplit
import Mathlib.GroupTheory.GroupAction.Quotient
namespace SiegelMass.Space
noncomputable section
universe u
variable {L K P : Space.{u}}
def Preserves (L K : Space.{u}) (g : L.M ≃ₗ[ℤ] K.M) : Prop :=
  ∀ x y, K.B (g x) (g y) = L.B x y
abbrev Iso (L K : Space.{u}) := {g : L.M ≃ₗ[ℤ] K.M // Preserves L K g}
def ident (L : Space.{u}) : Iso L L := ⟨LinearEquiv.refl ℤ _, fun _ _ ↦ rfl⟩
def comp (f : Iso L K) (g : Iso K P) : Iso L P :=
  ⟨f.val.trans g.val, fun x y ↦ (g.property _ _).trans (f.property x y)⟩
def inverse (f : Iso L K) : Iso K L := ⟨f.val.symm,fun x y ↦ by
  simpa using (f.property (f.val.symm x) (f.val.symm y)).symm⟩
def aut (L : Space.{u}) : Subgroup (L.M ≃ₗ[ℤ] L.M) where
  carrier := {e | Preserves L L e}
  one_mem' := fun _ _ ↦ rfl
  mul_mem' hf hg := (comp ⟨_,hg⟩ ⟨_,hf⟩).property
  inv_mem' hf := (inverse ⟨_,hf⟩).property

instance (L : Space.{u}) : MulAction (L.aut) L.UnitVector where
  smul g v := ⟨g.val v.val,(g.property _ _).trans v.property⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

variable (v : L.UnitVector) (w : K.UnitVector)
def extendLinear (f : Iso (L.perp v) (K.perp w)) : L.M ≃ₗ[ℤ] K.M :=
  (L.split v).trans (((LinearEquiv.refl ℤ ℤ).prodCongr f.val).trans (K.split w).symm)

theorem split_extend (f : Iso (L.perp v) (K.perp w)) (x : L.M) :
    K.split w (extendLinear v w f x) = (L.B v.val x, f.val (L.proj v x)) := by
  simp [extendLinear, split,w.property]

def extend (f : Iso (L.perp v) (K.perp w)) : Iso L K := by
  refine ⟨extendLinear v w f, fun x y ↦ ?_⟩
  have coord z := congrArg Prod.fst (split_extend v w f z)
  have rest z := congrArg Prod.snd (split_extend v w f z)
  change ∀ z, K.B w.val (extendLinear v w f z) = L.B v.val z at coord
  change ∀ z, K.proj w (extendLinear v w f z) = f.val (L.proj v z) at rest
  rw [K.decomposition_form w, coord,coord,rest,rest,f.property,← L.decomposition_form]

theorem extend_unit (f : Iso (L.perp v) (K.perp w)) : (extend v w f).val v.val = w.val := by
  apply (K.split w).injective
  change K.split w (extendLinear v w f v.val) = _
  rw [split_extend]
  simp [split,w.property,v.property]

theorem extend_perp (f : Iso (L.perp v) (K.perp w)) (x : L.O v) :
    (extend v w f).val x.val = (f.val x).val := by
  apply (K.split w).injective
  change K.split w (extendLinear v w f x.val) = _
  rw [split_extend]
  simp [split,show L.B v.val x.val = 0 from x.property,
    show K.B w.val (f.val x).val = 0 from (f.val x).property]

def restrict (g : Iso L K) (hg : g.val v.val = w.val) : Iso (L.perp v) (K.perp w) := by
  have maps (x : L.O v) : g.val x.val ∈ K.O w := by
    change K.B w.val (g.val x.val) = 0
    rw [← hg,g.property]; exact x.property
  have back (y : K.O w) : g.val.symm y.val ∈ L.O v := by
    change L.B v.val (g.val.symm y.val) = 0
    rw [← g.property,hg,LinearEquiv.apply_symm_apply]; exact y.property
  refine ⟨{ toFun := fun x ↦ ⟨g.val x.val,maps x⟩
            invFun := fun y ↦ ⟨g.val.symm y.val,back y⟩
            left_inv := fun x ↦ Subtype.ext (g.val.symm_apply_apply x.val)
            right_inv := fun y ↦ Subtype.ext (g.val.apply_symm_apply y.val)
            map_add' := fun x y ↦ Subtype.ext (map_add g.val x.val y.val)
            map_smul' := fun a x ↦ Subtype.ext (g.val.map_smul a x.val) }, ?_⟩
  exact fun x y ↦ g.property x.val y.val

def stabilizerEquiv (v : L.UnitVector) : MulAction.stabilizer L.aut v ≃* (L.perp v).aut where
  toFun g := restrict v v g.val (congrArg Subtype.val g.property)
  invFun f := ⟨extend v v f, Subtype.ext (extend_unit v v f)⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    conv_lhs => arg 2; rw [← L.decompose v x]
    conv_rhs => arg 2; rw [← L.decompose v x]
    simp only [map_add,map_smul]
    rw [extend_unit,extend_perp]
    have e : g.val.val v.val = v.val := congrArg Subtype.val g.property
    rw [e]; rfl
  right_inv f := by
    apply Subtype.ext
    apply LinearEquiv.ext
    intro x
    exact Subtype.ext (extend_perp v v f x)
  map_mul' _ _ := rfl
end
end SiegelMass.Space

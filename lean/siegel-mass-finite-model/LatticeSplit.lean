import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Tactic
namespace SiegelMass
noncomputable section
universe u
structure Space where
  M : Type u
  [add : AddCommGroup M]
  B : LinearMap.BilinForm ℤ M
  sym : ∀ x y, B x y = B y x
attribute [instance] Space.add
namespace Space
variable (L : Space.{u})
abbrev UnitVector := {v : L.M // L.B v v = 1}
abbrev O (v : L.UnitVector) := LinearMap.ker (L.B v.val)
abbrev perp (v : L.UnitVector) : Space where
  M := L.O v
  B := L.B.restrict (L.O v)
  sym := fun x y ↦ L.sym x.val y.val
def proj (v : L.UnitVector) : L.M →ₗ[ℤ] L.O v :=
  (LinearMap.id - (L.B v.val).smulRight v.val).codRestrict _ (fun x ↦ by
    change L.B v.val (x - L.B v.val x • v.val) = 0
    simp [v.property])
@[simp] theorem proj_val (v : L.UnitVector) (x : L.M) :
    (L.proj v x).val = x - L.B v.val x • v.val := rfl
@[simp] theorem proj_self (v : L.UnitVector) : L.proj v v.val = 0 := by
  apply Subtype.ext; simp [v.property]
@[simp] theorem proj_perp (v : L.UnitVector) (y : L.O v) : L.proj v y.val = y := by
  apply Subtype.ext; simp [show L.B v.val y.val = 0 from y.property]
def split (v : L.UnitVector) : L.M ≃ₗ[ℤ] ℤ × L.O v where
  toFun x := (L.B v.val x, L.proj v x)
  invFun z := z.1 • v.val + z.2.val
  left_inv x := by simp
  right_inv := fun ⟨a,y⟩ ↦ by simp [v.property,show L.B v.val y.val = 0 from y.property]
  map_add' := by simp
  map_smul' := by simp
theorem decompose (v : L.UnitVector) (x : L.M) :
    L.B v.val x • v.val + (L.proj v x).val = x := (L.split v).left_inv x
theorem decomposition_form (v : L.UnitVector) (x y : L.M) :
    L.B x y = L.B v.val x * L.B v.val y + (L.perp v).B (L.proj v x) (L.proj v y) := by
  change _ = _ + L.B (x - L.B v.val x • v.val) (y - L.B v.val y • v.val)
  simp [map_sub, LinearMap.sub_apply, L.sym x v.val, v.property]
theorem finrank_split [Module.Free ℤ L.M] [Module.Finite ℤ L.M] (v : L.UnitVector) :
    Module.finrank ℤ L.M = 1 + Module.finrank ℤ (L.O v) := by
  simpa [Module.finrank_prod] using (L.split v).finrank_eq

theorem perp_positive (h : ∀ x : L.M, x ≠ 0 → 0 < L.B x x) (v : L.UnitVector) :
    ∀ x : (L.perp v).M, x ≠ 0 → 0 < (L.perp v).B x x :=
  fun x hx ↦ h x.val (fun e ↦ hx (Subtype.ext e))

theorem perp_unimodular (h : Function.Bijective L.B) (v : L.UnitVector) :
    Function.Bijective (L.perp v).B := by
  constructor
  · intro x y e
    apply Subtype.ext
    apply h.1
    ext z
    have ep := DFunLike.congr_fun e (L.proj v z)
    change L.B x.val (z - L.B v.val z • v.val) = L.B y.val (z - L.B v.val z • v.val) at ep
    simpa [L.sym x.val v.val, L.sym y.val v.val,
      show L.B v.val x.val = 0 from x.property,show L.B v.val y.val = 0 from y.property] using ep
  · intro f
    obtain ⟨x,hx⟩ := h.2 (f.comp (L.proj v))
    have orth : L.B v.val x = 0 := by rw [L.sym, hx]; simp
    refine ⟨⟨x,orth⟩, ?_⟩
    ext z
    change L.B x z.val = f z
    rw [hx]; simp
end Space
end
end SiegelMass

import LocalRoots
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations

namespace KroneckerClass

noncomputable def primeIndexIdealsEquiv (R : Type*) [CommRing R] (p : ℕ) [hp : Fact p.Prime] :
    (R →+* ZMod p) ≃ {I : Ideal R // Nat.card (R ⧸ I) = p} := by
  classical
  have surj (f : R →+* ZMod p) : Function.Surjective f :=
    fun x ↦ ⟨(x.val : R), by simp⟩
  let k (f : R →+* ZMod p) : {I : Ideal R // Nat.card (R ⧸ I) = p} :=
    ⟨RingHom.ker f, (Nat.card_congr (RingHom.quotientKerEquivOfSurjective (surj f)).toEquiv).trans
      (by simp)⟩
  apply Equiv.ofBijective k
  constructor
  · intro f g he
    have hker : RingHom.ker f = RingHom.ker g := congrArg Subtype.val he
    ext x
    let n := (f x).val
    have hfx : f x = (n : ZMod p) := by simp [n]
    have hm : x - (n:R) ∈ RingHom.ker f := by simp [RingHom.mem_ker,hfx]
    rw [hker] at hm
    rw [RingHom.mem_ker,map_sub,map_natCast,sub_eq_zero] at hm
    exact hfx.trans hm.symm
  · intro I
    let : Finite (R ⧸ I.val) := Nat.finite_of_card_ne_zero (I.property.trans_ne hp.out.ne_zero)
    let := Fintype.ofFinite (R ⧸ I.val)
    let e := ZMod.ringEquivOfPrime (R ⧸ I.val) hp.out (Nat.card_eq_fintype_card.symm.trans I.property)
    refine ⟨e.symm.toRingHom.comp (Ideal.Quotient.mk I.val), Subtype.ext ?_⟩
    change RingHom.ker _ = _
    rw [RingHom.ker_comp_of_injective _ e.symm.injective, Ideal.mk_ker]

theorem primeIndex_count (a b : ℤ) (p : ℕ) [Fact p.Prime] :
    Nat.card {I : Ideal (QuadraticAlgebra ℤ a b) // Nat.card (QuadraticAlgebra ℤ a b ⧸ I) = p} =
      Nat.card (generatorRoots p a b) := by
  let e : generatorRoots p a b ≃ {u : ZMod p // u*u = a • 1 + b • u} :=
    Equiv.subtypeEquivRight fun u ↦ by simp [sq,zsmul_eq_mul,add_comm]
  let f := QuadraticAlgebra.lift (R := ℤ) (A := ZMod p) (a := a) (b := b)
  let g : (QuadraticAlgebra ℤ a b →ₐ[ℤ] ZMod p) ≃ (QuadraticAlgebra ℤ a b →+* ZMod p) :=
    { toFun := AlgHom.toRingHom
      invFun := fun u ↦ {u with commutes' := fun z ↦ map_intCast u z}
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact (Nat.card_congr (((e.trans f).trans g).trans (primeIndexIdealsEquiv _ p))).symm

end KroneckerClass

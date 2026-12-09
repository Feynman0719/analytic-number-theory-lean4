import E8Lattice
namespace GenusNine
open SiegelMass Space
noncomputable section

/-- Coordinates of the integral dual pairing on a shell lie in finite integer intervals. -/
theorem finite_shell (L : Space) [Module.Free ℤ L.M] [Module.Finite ℤ L.M]
    (pos : ∀ x : L.M, x ≠ 0 → 0 < L.B x x) (m : ℤ) :
    Finite {x : L.M // L.B x x = m} := by
  classical
  let b := Module.Free.chooseBasis ℤ L.M
  let bound i := m + L.B (b i) (b i)
  have nn (z : L.M) : 0 ≤ L.B z z := by
    by_cases hz : z = 0
    · simp [hz]
    · exact (pos z hz).le
  have interval (x : {x : L.M // L.B x x = m}) (i) :
      L.B x.val (b i) ∈ Set.Icc (-(bound i)) (bound i) := by
    have a := nn (x.val + b i)
    have c := nn (x.val - b i)
    simp only [map_add,LinearMap.add_apply,map_sub,LinearMap.sub_apply,L.sym (b i) x.val,x.property] at a c
    constructor <;> dsimp [bound] <;> omega
  apply Finite.of_injective (fun x i ↦ (⟨_,interval x i⟩ : Set.Icc _ _))
  intro x y h
  have eq := b.ext (f₁ := L.B x.val) (f₂ := L.B y.val) (fun i ↦ congrArg Subtype.val (congrFun h i))
  apply Subtype.ext
  by_contra ne
  have bad := pos (x.val-y.val) (sub_ne_zero.mpr ne)
  have zero : L.B (x.val-y.val) = 0 := by rw [map_sub,eq,sub_self]
  simp [zero] at bad

theorem finite_aut (L : Space) [Module.Free ℤ L.M] [Module.Finite ℤ L.M]
    (pos : ∀ x : L.M, x ≠ 0 → 0 < L.B x x) : Finite L.aut := by
  classical
  let b := Module.Free.chooseBasis ℤ L.M
  let level i := {x : L.M // L.B x x = L.B (b i) (b i)}
  let inst (i) : Finite (level i) := finite_shell L pos _
  apply Finite.of_injective (fun (g : L.aut) i ↦ (⟨g.val (b i),g.property _ _⟩ : level i))
  intro f g e
  apply Subtype.ext
  apply LinearEquiv.toLinearMap_injective
  exact b.ext (fun i ↦ congrArg Subtype.val (congrFun e i))
end
end GenusNine

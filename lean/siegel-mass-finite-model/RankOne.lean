import LatticeMass
namespace SiegelMass.RankOne
open Space
noncomputable section
abbrev line : Space where
  M := ℤ
  B := LinearMap.mul ℤ ℤ
  sym := Int.mul_comm

def first : line.UnitVector := ⟨1, rfl⟩

private theorem signs (v : line.UnitVector) : v.val = 1 ∨ v.val = -1 := by
  have h : (v.val : ℤ) * v.val = 1 := v.property
  exact mul_self_eq_one_iff.mp h

private theorem acts_transitively (v : line.UnitVector) : ∃ g : line.aut, g.val v.val = first.val := by
  rcases signs v with h|h
  · exact ⟨1,h⟩
  · let g : line.aut := ⟨LinearEquiv.neg ℤ,fun x y ↦ by
        change (-x : ℤ)*(-y) = x*y; ring⟩
    refine ⟨g,?_⟩
    change -(v.val : ℤ) = 1
    rw [h];decide

instance : Finite line.UnitVector := by
  classical
  apply Finite.of_injective (fun v : line.UnitVector ↦ decide (v.val = 1))
  intro x y h
  apply Subtype.ext
  rcases signs x with hx|hx <;> rcases signs y with hy|hy <;> simp_all

instance : Finite line.aut := by
  apply Finite.of_injective (fun g : line.aut ↦ (⟨g.val first.val, (g.property _ _).trans first.property⟩ : line.UnitVector))
  intro g f h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro x
  have e : g.val (1 : ℤ) = f.val 1 := congrArg Subtype.val h
  calc
    _ = (x : ℤ) • g.val (1 : ℤ) := by rw [← map_smul]; congr 1; exact (mul_one _).symm
    _ = (x : ℤ) • f.val (1 : ℤ) := by rw [e]
    _ = _ := by rw [← map_smul]; congr 1; exact mul_one _

/-- A single upper and lower isometry class, with the lower represented by the
orthogonal complement of 1 in the standard integral line. -/
theorem mass_line :
    (Nat.card line.UnitVector : ℚ) / Nat.card line.aut =
      1 / (Nat.card (line.perp first).aut : ℚ) := by
  have h := classSum_card_norm_one_eq_mass (fun _ : Unit ↦ line)
    (fun _ : Unit ↦ line.perp first) (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
    (fun _ v ↦ by
      obtain ⟨g,hg⟩ := acts_transitively v
      exact ⟨(),⟨restrict v first g hg⟩⟩)
    (fun _ ↦ ⟨(),first,⟨ident _⟩⟩)
  simpa using h
end
end SiegelMass.RankOne

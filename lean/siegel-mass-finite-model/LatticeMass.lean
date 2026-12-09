
import LatticeIsometry

namespace SiegelMass
open Space MulAction
noncomputable section
universe u
abbrev Orbits (L : Space.{u}) := orbitRel.Quotient L.aut L.UnitVector

private theorem orbit_weight (L : Space.{u}) [Finite L.UnitVector] [Finite L.aut]
    [Fintype (Orbits L)] :
    (Nat.card L.UnitVector : ℚ) / Nat.card L.aut =
      ∑ o : Orbits L, 1 / (Nat.card (L.perp o.out).aut : ℚ) := by
  classical
  let := Fintype.ofFinite L.UnitVector
  let := Fintype.ofFinite L.aut
  let inst (o : Orbits L) := Fintype.ofFinite (orbit L.aut o.out)
  let inst (o : Orbits L) := Fintype.ofFinite (stabilizer L.aut o.out)
  have total := Fintype.card_congr (selfEquivSigmaOrbits L.aut L.UnitVector)
  rw [Fintype.card_sigma] at total
  rw [Nat.card_eq_fintype_card,total,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro o _
  rw [← Nat.card_congr (stabilizerEquiv o.out).toEquiv]
  simp only [Nat.card_eq_fintype_card]
  have ho := card_orbit_mul_card_stabilizer_eq_card_group L.aut o.out
  have hs : (Fintype.card (stabilizer L.aut o.out) : ℚ) ≠ 0 := by positivity
  have hg : (Fintype.card L.aut : ℚ) ≠ 0 := by positivity
  field_simp
  exact_mod_cast ho

variable {ι κ : Type*} (U : ι → Space.{u}) (D : κ → Space.{u})

/-- Finite class representatives are irredundant. The lower list contains precisely the
isometry classes of all marked orthogonal complements of the upper list. -/
theorem classSum_card_norm_one_eq_mass [Fintype ι] [Fintype κ]
    [∀ i, Finite (U i).UnitVector] [∀ i, Finite (U i).aut]
    (upper_unique : ∀ i j, Nonempty (Iso (U i) (U j)) → i = j)
    (lower_unique : ∀ k l, Nonempty (Iso (D k) (D l)) → k = l)
    (closed : ∀ (i : ι) (v : (U i).UnitVector), ∃ k, Nonempty (Iso ((U i).perp v) (D k)))
    (exhaust : ∀ k, ∃ (i : ι) (v : (U i).UnitVector), Nonempty (Iso ((U i).perp v) (D k))) :
    ∑ i, (Nat.card (U i).UnitVector : ℚ) / Nat.card (U i).aut =
      ∑ k, 1 / (Nat.card (D k).aut : ℚ) := by
  classical
  let label (x : Σ i, Orbits (U i)) := (closed x.1 x.2.out).choose
  have iso (x : Σ i, Orbits (U i)) : Iso ((U x.1).perp x.2.out) (D (label x)) :=
    (closed x.1 x.2.out).choose_spec.some
  have inj : Function.Injective label := by
    rintro ⟨i,o⟩ ⟨j,p⟩ e
    let f := iso ⟨i,o⟩
    have g : Iso ((U j).perp p.out) (D (label ⟨i,o⟩)) := e ▸ iso ⟨j,p⟩
    let t := comp f (inverse g)
    obtain rfl := upper_unique i j ⟨extend o.out p.out t⟩
    have rel : orbitRel (U i).aut _ p.out o.out :=
      ⟨extend o.out p.out t, Subtype.ext (extend_unit o.out p.out t)⟩
    have eq := Quotient.sound rel
    rw [Quotient.out_eq,Quotient.out_eq] at eq
    cases eq
    rfl
  have surj : Function.Surjective label := by
    intro k
    obtain ⟨i,v,⟨f⟩⟩ := exhaust k
    let o : Orbits (U i) := Quotient.mk _ v
    have rel : orbitRel (U i).aut _ o.out v := Quotient.exact o.out_eq
    obtain ⟨g,hg⟩ := rel
    let t := restrict v o.out g (congrArg Subtype.val hg)
    exact ⟨⟨i,o⟩,lower_unique _ _ ⟨comp (inverse (iso ⟨i,o⟩)) (comp (inverse t) f)⟩⟩
  let e := Equiv.ofBijective label ⟨inj,surj⟩
  let inst (i : ι) := Fintype.ofFinite (Orbits (U i))
  calc
    _ = ∑ i, ∑ o : Orbits (U i), 1 / (Nat.card ((U i).perp o.out).aut : ℚ) :=
      Finset.sum_congr rfl fun i _ ↦ orbit_weight (U i)
    _ = ∑ x : Σ i, Orbits (U i), 1 / (Nat.card (D (e x)).aut : ℚ) := by
      rw [← Fintype.sum_sigma (f := fun x : Σ i, Orbits (U i) ↦ 1 / (Nat.card ((U x.1).perp x.2.out).aut : ℚ))]
      apply Finset.sum_congr rfl
      intro x _
      let f := iso x
      let equivAut : ((U x.1).perp x.2.out).aut ≃ (D (label x)).aut :=
        { toFun := fun g ↦ comp (inverse f) (comp g f)
          invFun := fun g ↦ comp f (comp g (inverse f))
          left_inv := fun g ↦ by apply Subtype.ext; apply LinearEquiv.ext; intro z; simp [comp,inverse]
          right_inv := fun g ↦ by apply Subtype.ext; apply LinearEquiv.ext; intro z; simp [comp,inverse] }
      rw [Nat.card_congr equivAut]
      rfl
    _ = _ := e.sum_comp (fun k ↦ 1 / (Nat.card (D k).aut : ℚ))
end
end SiegelMass


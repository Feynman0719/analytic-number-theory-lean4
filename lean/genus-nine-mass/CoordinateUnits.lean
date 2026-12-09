import E8Lattice
namespace GenusNine
open SiegelMass Space
noncomputable section
def sign : Bool → ℤ | false => 1 | true => -1
@[simp] theorem sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> decide
@[simp] theorem sign_ne (b : Bool) : sign b ≠ 0 := by cases b <;> decide

def axis {n : ℕ} (i : Fin n) (b : Bool) : (standard n).UnitVector :=
  ⟨Pi.single i (sign b), by rw [standard_apply]; simp [Pi.single_apply,ite_mul,mul_ite]⟩
theorem axis_pair {n : ℕ} (i : Fin n) (b : Bool) (x : Vec n) :
    (standard n).B (axis i b).val x = sign b * x i := by
  rw [standard_apply]; simp [axis,Pi.single_apply,ite_mul]
theorem axis_onto {n : ℕ} (v : (standard n).UnitVector) :
    ∃ i b, axis i b = v := by
  classical
  have h := v.property
  rw [standard_apply] at h
  obtain ⟨i,hi⟩ : ∃ i, v.val i ≠ 0 := by
    by_contra! e
    simp [e] at h
  let s := Finset.univ.erase i
  have e : ∑ j ∈ s, v.val j * v.val j + v.val i * v.val i = 1 :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).trans h
  have nonneg : 0 ≤ ∑ j ∈ s, v.val j * v.val j := Finset.sum_nonneg fun j _ ↦ mul_self_nonneg _
  have pos := mul_self_pos.mpr hi
  have one : v.val i * v.val i = 1 := by omega
  have rest : ∀ j, j ≠ i → v.val j = 0 := by
    intro j hj
    have eq := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦ mul_self_nonneg (v.val k))).mp
      (show ∑ k ∈ s, v.val k * v.val k = 0 by omega) j (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ _⟩)
    exact (mul_self_eq_zero.mp eq)
  obtain ⟨b,hb⟩ : ∃ b, sign b = v.val i := by
    rcases mul_self_eq_one_iff.mp one with h|h
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  refine ⟨i,b,Subtype.ext (funext fun j ↦ ?_)⟩
  by_cases hj : j = i
  · subst j;simpa [axis] using hb
  · simp [axis,Pi.single_eq_of_ne hj,rest j hj]

def axes (n : ℕ) : (Fin n × Bool) ≃ (standard n).UnitVector :=
  Equiv.ofBijective (fun x ↦ axis x.1 x.2) (by
    constructor
    · rintro ⟨i,b⟩ ⟨j,c⟩ h
      have atI := congrArg (fun v : (standard n).UnitVector ↦ v.val i) h
      change (Pi.single i (sign b) : Vec n) i = (Pi.single j (sign c) : Vec n) i at atI
      obtain rfl : i = j := by
        by_contra ne
        simp [Pi.single_eq_of_ne ne] at atI
      simp at atI
      cases b <;> cases c <;> simp_all [sign]
    · intro v; obtain ⟨i,b,e⟩ := axis_onto v; exact ⟨(i,b),e⟩)
theorem standard_card (n : ℕ) : Nat.card (standard n).UnitVector = 2*n := by
  rw [← Nat.card_congr (axes n)]
  simp [Nat.card_eq_fintype_card,Nat.mul_comm]

def deleteAxis {n : ℕ} (i : Fin (n+1)) (b : Bool) :
    Iso ((standard (n+1)).perp (axis i b)) (standard n) := by
  have van (x : (standard (n+1)).O (axis i b)) : x.val i = 0 := by
    have h := x.property
    change (standard (n+1)).B (axis i b).val x.val = 0 at h
    rw [axis_pair] at h; exact (mul_eq_zero.mp h).resolve_left (sign_ne b)
  refine ⟨{ toFun := fun x j ↦ x.val (i.succAbove j)
            invFun := fun y ↦ ⟨i.insertNth (0 : ℤ) y,?_⟩
            left_inv := ?_
            right_inv := ?_
            map_add' := fun _ _ ↦ rfl
            map_smul' := fun _ _ ↦ rfl }, ?_⟩
  · change (standard (n+1)).B (axis i b).val _ = 0
    rw [axis_pair,Fin.insertNth_apply_same,mul_zero]
  · intro x; apply Subtype.ext
    exact i.insertNth_eq_iff.mpr ⟨(van x).symm,rfl⟩
  · intro y; funext j; exact Fin.insertNth_apply_succAbove (α := fun _ ↦ ℤ) i 0 y j
  · intro x y
    change (standard n).B _ _ = (standard (n+1)).B x.val y.val
    rw [standard_apply,standard_apply,Fin.sum_univ_succAbove _ i]
    simp [van]
end
end GenusNine

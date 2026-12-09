import LatticeMass
import Mathlib.LinearAlgebra.Matrix.Cartan.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
namespace GenusNine
open SiegelMass
noncomputable section
abbrev Vec (n : ℕ) := Fin n → ℤ
abbrev standard (n : ℕ) : Space where
  M := Vec n
  B := Matrix.toBilin' 1
  sym := (Matrix.isSymm_toBilin'_iff_isSymm.mpr Matrix.isSymm_one).eq
theorem standard_apply {n : ℕ} (x y : Vec n) :
    (standard n).B x y = ∑ i, x i * y i := by simp [standard,Matrix.toBilin'_apply',dotProduct]
abbrev E8 : Space where
  M := Vec 8
  B := (CartanMatrix.E 8).toBilin'
  sym := (Matrix.isSymm_toBilin'_iff_isSymm.mpr (CartanMatrix.E_isSymm 8)).eq
theorem E8_det : (CartanMatrix.E 8).det = 1 := CartanMatrix.E₈_det

private def halfNorm (x : Vec 8) : ℤ :=
  ∑ i, x i ^ 2 - (x 0*x 2 + x 1*x 3 + x 2*x 3 + x 3*x 4 + x 4*x 5 + x 5*x 6 + x 6*x 7)

private theorem twice_half (x : Vec 8) : E8.B x x = 2 * halfNorm x := by
  change (CartanMatrix.E 8).toBilin' x x = _
  simp [Matrix.toBilin'_apply, CartanMatrix.E_eight_eq, halfNorm, Fin.sum_univ_eight]
  ring

theorem E8_even (x : E8.M) : Even (E8.B x x) :=
  ⟨halfNorm x, by rw [twice_half];ring⟩

private def coords (x : Vec 8) : Vec 8 :=
  ![x 0 + 2*x 1 - 2*x 2, -x 0 + 2*x 1 + 2*x 2 - 2*x 3,
    -x 0 + 2*x 3 - 2*x 4, -x 0 + 2*x 4 - 2*x 5,
    -x 0 + 2*x 5 - 2*x 6, -x 0 + 2*x 6 - 2*x 7, -x 0 + 2*x 7, x 0]

private theorem energy (x : Vec 8) : 4 * E8.B x x = ∑ i, (coords x i)^2 := by
  rw [twice_half]
  simp [coords,halfNorm,Fin.sum_univ_eight]
  ring

theorem E8_positive (x : E8.M) (hx : x ≠ 0) : 0 < E8.B x x := by
  by_contra! h
  have zero : ∑ i, (coords x i)^2 = 0 :=
    le_antisymm (by rw [← energy]; linarith) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have eq (i : Fin 8) : coords x i = 0 := by
    have e := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (coords x i))).mp zero i (Finset.mem_univ i)
    exact pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp e
  apply hx
  funext i
  have h0 := eq 0; have h1 := eq 1; have h2 := eq 2; have h3 := eq 3
  have h4 := eq 4; have h5 := eq 5; have h6 := eq 6; have h7 := eq 7
  simp [coords] at h0 h1 h2 h3 h4 h5 h6 h7
  have z0 : x 0 = (0:ℤ) := by omega
  have z1 : x 1 = (0:ℤ) := by omega
  have z2 : x 2 = (0:ℤ) := by omega
  have z3 : x 3 = (0:ℤ) := by omega
  have z4 : x 4 = (0:ℤ) := by omega
  have z5 : x 5 = (0:ℤ) := by omega
  have z6 : x 6 = (0:ℤ) := by omega
  have z7 : x 7 = (0:ℤ) := by omega
  fin_cases i <;> assumption

theorem E8_min (x : E8.M) (hx : x ≠ 0) : 2 ≤ E8.B x x := by
  have h := E8_positive x hx
  obtain ⟨k,hk⟩ := E8_even x
  omega
instance : IsEmpty E8.UnitVector := ⟨fun x ↦ by
  obtain ⟨k,h⟩ := E8_even x.val
  have e := x.property
  omega⟩
end
end GenusNine

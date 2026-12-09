import MixedLattice
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.NumberTheory.Padics.PadicIntegers
namespace GenusNine
open Matrix
noncomputable section
abbrev IX := Fin 8 ⊕ Fin 1
def mixedGram : Matrix IX IX ℤ := fromBlocks (CartanMatrix.E 8) 0 0 1
def mixedBasis : Module.Basis IX ℤ mixed.M :=
  (Pi.basisFun ℤ (Fin 8)).prod (Module.Basis.singleton (Fin 1) ℤ)

theorem mixedGram_eq : mixed.B.toMatrix mixedBasis = mixedGram := by
  ext i j
  rw [LinearMap.BilinForm.toMatrix_apply,mixed_apply]
  cases i <;> cases j <;> simp [mixedBasis,mixedGram,Pi.basisFun_apply,E8,Matrix.one_apply]
  exact Subsingleton.elim _ _

theorem mixed_det : mixedGram.det = 1 := by simp [mixedGram,E8_det]

/-- Rows are ambient coordinates; columns give the doubled simple roots and the last unit line. -/
private def doubled : Matrix (Fin 9) (Fin 9) ℤ := !![
  1,2,-2,0,0,0,0,0,0;
  -1,2,2,-2,0,0,0,0,0;
  -1,0,0,2,-2,0,0,0,0;
  -1,0,0,0,2,-2,0,0,0;
  -1,0,0,0,0,2,-2,0,0;
  -1,0,0,0,0,0,2,-2,0;
  -1,0,0,0,0,0,0,2,0;
  1,0,0,0,0,0,0,0,0;
  0,0,0,0,0,0,0,0,2]

/-- Seven consecutive differences, one fractional root, and the all-ones unit line,
all with common denominator three. -/
private def tripled : Matrix (Fin 9) (Fin 9) ℤ := !![
  3,-2,0,0,0,0,0,0,1;
  -3,-2,3,0,0,0,0,0,1;
  0,-2,-3,3,0,0,0,0,1;
  0,1,0,-3,3,0,0,0,1;
  0,1,0,0,-3,3,0,0,1;
  0,1,0,0,0,-3,3,0,1;
  0,1,0,0,0,0,-3,3,1;
  0,1,0,0,0,0,0,-3,1;
  0,1,0,0,0,0,0,0,1]

private def relabel (M : Matrix (Fin 9) (Fin 9) ℤ) : Matrix IX IX ℤ :=
  M.submatrix finSumFinEquiv finSumFinEquiv

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem double_check : (relabel doubled)ᵀ * relabel doubled = (2:ℤ)^2 • mixedGram := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem triple_check : (relabel tripled)ᵀ * relabel tripled = (3:ℤ)^2 • mixedGram := by decide

private theorem clear_denominator {R : Type*} [CommRing R] (d : ℤ) (hd : IsUnit (d : R))
    (M : Matrix IX IX ℤ) (h : Mᵀ*M = d^2 • mixedGram) :
    ∃ A : Matrix IX IX R, IsUnit A ∧ Aᵀ*A = mixedGram.map (Int.castRingHom R) := by
  obtain ⟨u,hu⟩ := hd
  let f := Int.castRingHom R
  let A := M.map f
  have cast : Aᵀ*A = (u:R)^2 • mixedGram.map f := by
    calc
      _ = f.mapMatrix (Mᵀ*M) := (map_mul f.mapMatrix _ _).symm
      _ = _ := by rw [h]; ext i j; change f (_ * _) = _ * _; simp [hu,f]
  let T := (↑u⁻¹ : R) • A
  have gram : Tᵀ*T = mixedGram.map f := by
    dsimp only [T]; rw [transpose_smul,Matrix.smul_mul,Matrix.mul_smul,cast,smul_smul,smul_smul]
    simp [sq, mul_assoc]
  refine ⟨T,?_,gram⟩
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  have det := congrArg Matrix.det gram
  change (Tᵀ*T).det = (f.mapMatrix mixedGram).det at det
  rw [det_mul,det_transpose,← RingHom.map_det,mixed_det,map_one] at det
  exact isUnit_of_mul_isUnit_left (det.symm ▸ isUnit_one)

/-- Congruence of the two upper Gram matrices over every commutative local ring. -/
theorem local_congruence (R : Type*) [CommRing R] [IsLocalRing R] :
    ∃ A : Matrix IX IX R, IsUnit A ∧ Aᵀ*A = mixedGram.map (Int.castRingHom R) := by
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (show (-(2:R))+3=1 by ring) with h|h
  · apply clear_denominator 2 _ (relabel doubled) double_check
    simpa using h
  · apply clear_denominator 3 _ (relabel tripled) triple_check
    simpa using h

theorem upper_same_genus :
    (∀ (p : ℕ) [Fact p.Prime], ∃ A : Matrix IX IX ℤ_[p],
      IsUnit A ∧ Aᵀ*A = mixedGram.map (Int.castRingHom ℤ_[p])) ∧
    (∃ A : Matrix IX IX ℝ, IsUnit A ∧ Aᵀ*A = mixedGram.map (Int.castRingHom ℝ)) :=
  ⟨fun p _ ↦ local_congruence ℤ_[p],local_congruence ℝ⟩
end
end GenusNine

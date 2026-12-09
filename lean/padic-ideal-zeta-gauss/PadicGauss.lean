import PadicCharacter
import Mathlib.MeasureTheory.Integral.Pi

/-! Quadratic differencing over prime-power residues and the exact norm of the p-adic Haar integral. -/

open MeasureTheory
open scoped ComplexConjugate
namespace PadicMass
noncomputable section
variable {p : ℕ} [Fact p.Prime]

private theorem gaussian_square {N : ℕ} [NeZero N] (a : ZMod N) (hu : IsUnit (2*a)) :
    ‖∑ x : ZMod N, ZMod.stdAddChar (a*x^2)‖^2 = (N : ℝ) := by
  let ψ := ZMod.stdAddChar (N := N)
  let G := ∑ x, ψ (a*x^2)
  have translate (y : ZMod N) : (∑ x, ψ (a*x^2 + -(a*y^2))) =
      ∑ t, ψ (a*t^2) * ψ (y*(2*a*t)) := by
    rw [← Equiv.sum_comp (Equiv.addRight y) (fun x ↦ ψ (a*x^2 + -(a*y^2)))]
    apply Finset.sum_congr rfl
    intro t _
    rw [← ψ.map_add_eq_mul]
    congr 1
    change a*(t+y)^2 + -(a*y^2) = _
    ring
  have eval : G * conj G = (N : ℂ) := by
    dsimp only [G]
    rw [map_sum,Finset.mul_sum]
    simp_rw [Finset.sum_mul,← ψ.map_neg_eq_conj,← ψ.map_add_eq_mul,translate]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,AddChar.sum_mulShift _ (show ψ.IsPrimitive from ZMod.isPrimitive_stdAddChar N),
      hu.mul_right_eq_zero]
    simp [mul_ite,ψ]
  have h := congrArg norm eval
  rw [norm_mul,Complex.norm_conj] at h
  simpa [G,ψ,sq] using h

theorem norm_line (hp : Odd p) (b : ℚ_[p]) :
    ‖∫ w : ℤ_[p], character (b*((w^2 : ℤ_[p]) : ℚ_[p])) ∂intHaar p‖ =
      ((p^depth b : ℕ) : ℝ)^(-(1:ℝ)/2) := by
  let k := depth b
  let a := modPow p k (numerator b)
  have hu : IsUnit a := by
    by_cases h : k = 0
    · have : Subsingleton (ZMod (p^k)) := by simp only [h,pow_zero]; infer_instance
      exact isUnit_of_subsingleton _
    · exact (numerator_unit h).map _
  have h₂ : IsUnit (2 : ZMod (p^k)) := (ZMod.isUnit_iff_coprime 2 _).mpr (hp.pow : Odd (p^k)).coprime_two_left
  have line (w : ℤ_[p]) : character (b*((w^2 : ℤ_[p]) : ℚ_[p])) =
      ZMod.stdAddChar (a*(modPow p k w)^2) := by
    change standard _ = _
    rw [standard_mul,residueChar,map_mul,map_pow]
  simp_rw [line]
  rw [haar_average p k (fun x ↦ ZMod.stdAddChar (a*x^2)),norm_mul,norm_inv]
  have root := congrArg Real.sqrt (gaussian_square a (h₂.mul hu))
  rw [Real.sqrt_sq (norm_nonneg _),Real.sqrt_eq_rpow] at root
  rw [root]
  have pos : 0 < ((p^k : ℕ) : ℝ) := by exact_mod_cast pow_pos (Fact.out : p.Prime).pos _
  change _ = ((p^k : ℕ) : ℝ)^(-(1:ℝ)/2)
  rw [show -(1:ℝ)/2 = -1 + 1/2 by ring,Real.rpow_add pos,Real.rpow_neg_one]
  simp

def gauss (b : ℚ_[p]) (n : ℕ) : ℂ :=
  ∫ w : Fin n → ℤ_[p], character (b*((∑ i, (w i)^2 : ℤ_[p]) : ℚ_[p]))
    ∂Measure.pi (fun _ ↦ intHaar p)

theorem norm_gauss (hp : Odd p) (b : ℚ_[p]) (n : ℕ) :
    ‖gauss b n‖ = ((p^depth b : ℕ) : ℝ)^(-(n:ℝ)/2) := by
  have factor (s : Finset (Fin n)) (w : Fin n → ℤ_[p]) :
      character (b*((∑ i ∈ s, (w i)^2 : ℤ_[p]) : ℚ_[p])) =
      ∏ i ∈ s, character (b*(((w i)^2 : ℤ_[p]) : ℚ_[p])) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,PadicInt.coe_add,mul_add,AddChar.map_add_eq_mul,ih]
  unfold gauss
  simp_rw [factor]
  rw [integral_fintype_prod_eq_pow (ι := Fin n) (μ := intHaar p) (fun w : ℤ_[p] ↦ character (b*((w^2 : ℤ_[p]) : ℚ_[p]))), Fintype.card_fin,norm_pow,norm_line hp,
    ← Real.rpow_natCast,← Real.rpow_mul (by positivity)]
  congr 1;ring
end
end PadicMass

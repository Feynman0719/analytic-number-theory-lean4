import Mathlib.Analysis.Fourier.PoissonSummation
import Mathlib.Tactic

open Complex MeasureTheory
open scoped SchwartzMap FourierTransform

noncomputable section
namespace Conrey

private theorem character_phase (l : ℤ) (u : ℝ) :
    fourier l (u : UnitAddCircle) = Complex.exp (2 * (Real.pi : ℂ) * I * l * u) := by
  rw [fourier_coe_apply]
  simp

theorem progression_poisson_real_shift (F : 𝓢(ℝ, ℂ)) (q : ℕ) (hq : 0 < q) (a : ℝ) :
    (∑' j : ℤ, F ((a : ℝ) + (q : ℝ) * j)) =
      (q : ℂ)⁻¹ * ∑' l : ℤ,
        Complex.exp (2 * (Real.pi : ℂ) * I * l * a / q) * (𝓕 F) ((l : ℝ) / q) := by
  have qpos : 0 < (q : ℝ) := by exact_mod_cast hq
  let e := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (q : ℝ) qpos.ne')
  let G := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e F
  have scale (x : ℝ) : G x = F ((q : ℝ) * x) := by
    change F (x * (q : ℝ)) = _
    rw [mul_comm]
  have freq (v : ℝ) : (𝓕 G) v = (q : ℂ)⁻¹ * (𝓕 F) (v / q) := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul,
      Real.fourier_real_eq_integral_exp_smul]
    let f := fun y : ℝ ↦ Complex.exp ((↑(-2 * Real.pi * y * (v / q)) : ℂ) * I) • F y
    have eqn (x : ℝ) :
        Complex.exp ((↑(-2 * Real.pi * x * v) : ℂ) * I) • G x = f (q * x) := by
      dsimp only [f]
      rw [scale]
      congr 4
      field_simp
    simp_rw [eqn]
    rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr qpos)]
    simp [f, Complex.real_smul]
  calc
    _ = ∑' j : ℤ, G ((a : ℝ)/q+j) := by
      apply tsum_congr
      intro j
      rw [scale]
      congr 1
      field_simp
    _ = _ := by
      rw [G.tsum_eq_tsum_fourier, ← tsum_mul_left]
      apply tsum_congr
      intro l
      rw [freq, character_phase, Complex.ofReal_div, Complex.ofReal_natCast]
      rw [mul_div_assoc]
      ring

theorem progression_poisson (F : 𝓢(ℝ, ℂ)) (q : ℕ) (hq : 0 < q) (a : ℤ) :
    (∑' j : ℤ, F ((a : ℝ) + (q : ℝ) * j)) =
      (q : ℂ)⁻¹ * ∑' l : ℤ,
        Complex.exp (2 * (Real.pi : ℂ) * I * l * a / q) * (𝓕 F) ((l : ℝ) / q) := by
  simpa only [Complex.ofReal_intCast] using progression_poisson_real_shift F q hq (a : ℝ)

theorem poisson_unit_period (F : 𝓢(ℝ, ℂ)) (x : ℝ) :
    (∑' j : ℤ, F (x + j)) = ∑' l : ℤ, (𝓕 F) (l : ℝ) * fourier l (x : UnitAddCircle) := by
  simpa only [character_phase, Nat.cast_one, one_mul, inv_one, div_one, mul_comm ((𝓕 F) _)]
    using progression_poisson_real_shift F 1 (by decide) x

theorem poisson_unit_step (F : 𝓢(ℝ, ℂ)) (a : ℤ) :
    (∑' j : ℤ, F ((a : ℝ) + j)) = ∑' l : ℤ, (𝓕 F) (l : ℝ) := by
  have phase (l : ℤ) : Complex.exp (2 * (Real.pi : ℂ) * I * l * a) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (l*a) using 2
    push_cast
    ring
  simpa only [Nat.cast_one, one_mul, inv_one, div_one, phase] using
    progression_poisson F 1 (by decide) a

theorem progression_five_phase :
    fourier (1 : ℤ) (↑((4 : ℝ)/5) : UnitAddCircle) =
      Complex.exp (2 * (Real.pi : ℂ) * I * (4/5)) := by
  rw [character_phase]
  push_cast
  ring_nf

end Conrey

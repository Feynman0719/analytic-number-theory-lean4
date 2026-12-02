import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Tactic

noncomputable section
open Real Complex MeasureTheory Set
namespace Newman

def mode (n : ℕ) (u : ℝ) : ℝ :=
  (2 * π^2 * (n:ℝ)^4 * Real.exp (9*u) - 3 * π * (n:ℝ)^2 * Real.exp (5*u)) *
    Real.exp (-π * (n:ℝ)^2 * Real.exp (4*u))

def Phi (u : ℝ) : ℝ := ∑' n : ℕ, mode n u

def H (t : ℝ) (z : ℂ) : ℂ :=
  ∫ u in Ioi (0 : ℝ), ((Real.exp (t*u^2) * Phi u : ℝ) : ℂ) * Complex.cos (z*u)

def xi (s : ℂ) : ℂ := (1 + s * (s-1) * completedRiemannZeta₀ s) / 2

def X (ε : ℝ) (s : ℂ) : ℂ :=
  (↑(Real.sqrt (π*ε)) : ℂ)⁻¹ *
    ∫ v : ℝ, (Real.exp (-v^2/ε) : ℂ) * xi (s + I*v)

theorem xi_eq_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s*(s-1)*completedRiemannZeta s/2 := by
  rw [xi, completedRiemannZeta_eq]
  field_simp [h0, sub_ne_zero.mpr (Ne.symm h1)]
  ring

theorem xi_eq_zeta {s : ℂ} (hs : 1 < s.re) :
    xi s = s*(s-1)*Gammaℝ s*riemannZeta s/2 := by
  have h0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have h1 : s ≠ 1 := by rintro rfl; norm_num at hs
  rw [xi_eq_completed h0 h1, riemannZeta_def_of_ne_zero h0]
  field_simp [Gammaℝ_ne_zero_of_re_pos (lt_trans zero_lt_one hs)]

theorem xi_endpoints : xi 0 = 1/2 ∧ xi 1 = 1/2 := by simp [xi]

theorem xi_reflect (s : ℂ) : xi (1-s) = xi s := by
  simp only [xi, completedRiemannZeta₀_one_sub]
  ring

theorem xi_entire : Differentiable ℂ xi := by
  unfold xi
  have hz : Differentiable ℂ (fun s => completedRiemannZeta₀ s) := differentiable_completedZeta₀
  fun_prop

theorem H_even (t : ℝ) (z : ℂ) : H t (-z) = H t z := by simp [H, neg_mul]

private theorem summable_poly_gauss (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ => (n:ℝ)^k * Real.exp (-c*(n:ℝ)^2)) := by
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ (Real.summable_pow_mul_exp_neg_nat_mul k hc)
  intro n
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  have h : (n:ℝ) ≤ (n:ℝ)^2 := by exact_mod_cast (show n ≤ n^2 by simpa [pow_two] using Nat.le_mul_self n)
  nlinarith [mul_le_mul_of_nonneg_left h hc.le]

theorem summable_mode (u : ℝ) : Summable (fun n => mode n u) := by
  have hc : 0 < π * Real.exp (4*u) := by positivity
  have s4 := (summable_poly_gauss 4 hc).mul_left (2*π^2 * Real.exp (9*u))
  have s2 := (summable_poly_gauss 2 hc).mul_left (3*π * Real.exp (5*u))
  apply (s4.sub s2).congr
  intro n
  dsimp [mode]
  rw [show -π * (n:ℝ)^2 * Real.exp (4*u) = -(π * Real.exp (4*u))*(n:ℝ)^2 by ring]
  ring

end Newman

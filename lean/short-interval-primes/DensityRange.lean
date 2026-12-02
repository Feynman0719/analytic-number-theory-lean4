import Closure
set_option autoImplicit false
open Real Ingham InghamFinish
namespace ShortPrimes
theorem density_below_seven_eighths : ∃ C : ℝ, 0<C ∧ ∀ σ T : ℝ,
    1/2≤σ → σ≤7/8 → 2≤T →
    (zeroCount σ T:ℝ)≤C*T^((8/3:ℝ)*(1-σ))*(log T)^3 := by
  obtain ⟨C,hC,H⟩ := uniform_log_three
  refine ⟨C,hC,?_⟩
  intro σ T lo hi ht
  apply (H σ T lo (by linarith) ht).trans
  have e : exponent σ ≤ (8/3)*(1-σ) := by
    apply (div_le_iff₀ (by linarith : 0<2-σ)).mpr
    nlinarith [mul_nonneg (show 0≤7/8-σ by linarith) (show 0≤1-σ by linarith)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith : 1≤T) e) hC.le) (pow_nonneg (log_nonneg (by linarith)) 3)

theorem positive_exponent {θ : ℝ} (lo : 5/8<θ) (hi : θ<2/3) :
    ∃ σ : ℝ, 7/8<σ ∧ σ<1 ∧ 0<σ-1+(1-θ)*exponent σ := by
  let σ := 3*θ/2
  have a : 7/8<σ := by dsimp [σ];linarith
  have b : σ<1 := by dsimp [σ];linarith
  refine ⟨σ,a,b,?_⟩
  have id : σ-1+(1-θ)*exponent σ=(1-σ)*(1+σ-3*θ)/(2-σ) := by
    unfold exponent;field_simp [show 2-σ≠0 by linarith];ring
  rw [id]
  exact div_pos (mul_pos (by linarith) (by dsimp [σ];linarith)) (by linarith)

theorem classical_boundary {x α c : ℝ} (hx : 1<x) (ha : 0<α) :
    x^(-c/log (x^α))=exp (-c/α) := by
  rw [Real.log_rpow (by linarith), Real.rpow_def_of_pos (by linarith)]
  congr 1
  field_simp [(Real.log_pos hx).ne']

end ShortPrimes

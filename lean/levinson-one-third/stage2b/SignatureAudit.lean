import ShiftedMoment
set_option autoImplicit false
open Complex Set Filter Metric MeasureTheory
open scoped Topology
open Levinson.Young
#check @reciprocal_polylog
#check @young_lemma_seven
#check @young_lemma_three
#check @momentConstant_integral
#check @monomialDensity_deriv

-- The linear/linear case of the factorial-normalized original integral (6.4).
example {K : ℝ} (kp : 0 < K) : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ M : ℝ in atTop, ∀ α β : ℂ,
    ‖α‖ ≤ K/Real.log M → ‖β‖ ≤ K/Real.log M →
    ‖factorialPerronJ M (1/16) 0 0 α β -
      (Real.log M:ℂ)*(∫ u : ℝ in 0..1, (1+α*Real.log M*u)*(1+β*Real.log M*u))‖ ≤ C := by
  simpa [monomialDensity] using young_lemma_seven kp 0 0

-- An independently written specialization at the centre of the closed bidisc.
example : ∃ J : ℕ, ∀ W : ℝ, 0 ≤ W → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop, ∀ w : ℝ → ℂ,
    Window X W J w → (∀ t ∈ Icc (X/4) (2*X), ‖w t‖ ≤ 1) →
    ‖youngMoment X 1 (1/4) Polynomial.X w 0 0 -
      momentConstant Polynomial.X (Real.log X) (Real.log (X^(1/4:ℝ))) 0 0 * (∫ t,w t)‖ ≤ C*X/Real.log X := by
  obtain ⟨J,est⟩ := young_lemma_three (θ:=1/4) (K:=1) Polynomial.X (by simp) (by simp) (by norm_num) (by norm_num) zero_lt_one
  refine ⟨J,fun W hw ↦ ?_⟩
  obtain ⟨C,cp,bd⟩ := est W hw
  refine ⟨C,cp,?_⟩
  filter_upwards [bd,eventually_ge_atTop (2:ℝ)] with X bd big
  intro w win amp
  have z : ‖(0:ℂ)‖ ≤ 1/Real.log X := by rw [norm_zero]; exact one_div_nonneg.mpr (Real.log_nonneg (by linarith))
  exact bd win amp 1 0 0 z z

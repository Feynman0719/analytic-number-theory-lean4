import HeatEntire
import Mathlib.Analysis.Complex.JensenFormula

noncomputable section
open MeasureTheory Complex Real Set Metric Function MeromorphicOn

namespace Newman
theorem heat_growth : ∃ C : ℝ, 1 ≤ C ∧ ∀ (t R : ℝ), t ≤ 0 → 0 ≤ R →
    ∀ z : ℂ, ‖z‖ ≤ R → ‖H t z‖ ≤ C * Real.exp ((R+10)*Real.log (R+10)) := by
  obtain ⟨C,hC,major⟩ := phi_envelope
  refine ⟨C,hC,fun t R ht hR z hz => ?_⟩
  let a := R+10
  have ha : 0<a := by unfold a; linarith
  let K := C*Real.exp (a*Real.log a)
  have hK : 0 ≤ K := mul_nonneg (by linarith) (Real.exp_nonneg _)
  unfold H
  apply (norm_integral_le_of_norm_le ((integrableOn_exp_neg_Ioi 0).const_mul K) ?_).trans_eq
  · rw [integral_const_mul,integral_exp_neg_Ioi,neg_zero,Real.exp_zero,mul_one]
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have hu' : 0 ≤ u := le_of_lt hu
    have ht' : Real.exp (t*u^2) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht (sq_nonneg _))
    have he1 := Real.add_one_le_exp (4*u-Real.log a)
    have he2 : a*Real.exp (4*u-Real.log a) = Real.exp (4*u) := by rw [Real.exp_sub,Real.exp_log ha]; field_simp
    have him : |(z*u).im| ≤ R*u := by
      simp [Complex.mul_im,abs_mul,abs_of_nonneg hu']
      exact mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans hz) hu'
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    calc
      _ ≤ (C*Real.exp (9*u-Real.exp (4*u)))*Real.exp (R*u) := by
        apply mul_le_mul _ ((norm_cos_bound _).trans (Real.exp_le_exp.mpr him)) (norm_nonneg _) (by positivity)
        exact (mul_le_of_le_one_left (abs_nonneg _) ht').trans (major u hu')
      _ = C * Real.exp (9*u-Real.exp (4*u)+R*u) := by rw [Real.exp_add]; ring
      _ ≤ C * Real.exp (a*Real.log a-u) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by linarith)
        have hh := mul_le_mul_of_nonneg_left he1 ha.le
        rw [he2] at hh
        dsimp [a] at *
        nlinarith [mul_nonneg hR hu']
      _ = K*Real.exp (-u) := by rw [Real.exp_sub,Real.exp_neg]; unfold K; ring

theorem heat_zero_count : ∃ C : ℝ, 1 ≤ C ∧ ∀ (t r : ℝ), t ≤ 0 → 0 < r →
    (↑(∑ᶠ z, divisor (H t) (closedBall 0 r) z) : ℝ) ≤
    (Real.log C+(2*r+10)*Real.log (2*r+10)-Real.log ‖H t 0‖)/Real.log 2 := by
  obtain ⟨C,hC,h⟩ := heat_growth
  refine ⟨C,hC,fun t r ht hr => ?_⟩
  let A := 2*r+10
  have hA : 1≤A := by dsimp [A]; linarith
  have hnon := heat_zero_pos ht
  have h0 : H t 0 ≠ 0 := by intro hh; rw [hh] at hnon; simp at hnon
  have hm : 1 ≤ C*Real.exp (A*Real.log A) :=
    one_le_mul_of_one_le_of_one_le hC (Real.one_le_exp (mul_nonneg (by linarith) (Real.log_nonneg hA)))
  have ha := Complex.analyticOnNhd_univ_iff_differentiable.mpr (heat_entire ht)
  have hJ := AnalyticOnNhd.sum_divisor_le (c := (0:ℂ)) (r := r) (R := 2*r)
    (abs_pos.mpr hr.ne') (by rw [abs_of_pos hr,abs_of_pos (by positivity : 0<2*r)]; linarith)
    hm (ha.mono (subset_univ _)) h0 (by
      intro z hz
      apply h t (2*r) ht (by positivity)
      simpa [mem_sphere,abs_of_pos (by positivity : 0<2*r)] using hz.le)
  rw [abs_of_pos hr,Real.log_div (by positivity) (norm_ne_zero_iff.mpr h0),
    Real.log_mul (by linarith : C≠0) (Real.exp_pos _).ne',Real.log_exp,
    mul_div_cancel_right₀ _ hr.ne'] at hJ
  exact hJ

end Newman

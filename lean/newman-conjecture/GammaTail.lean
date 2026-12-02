import GammaSlope

noncomputable section
open Complex MeasureTheory Real Set
namespace Newman

theorem gaussian_prefactor_tail {ε R : ℝ} (he : 0<ε) (hR : 24*ε ≤ R)
    {s : ℂ} (hs : 2≤s.re) :
    ‖∫ v in {v : ℝ | R ≤ |v|}, (density ε v:ℂ) * (prefactor (s+I*v)/prefactor s)‖ ≤
      Real.exp (-R^2/(4*ε)) * Real.sqrt (2*π*ε) := by
  let E := Real.exp (-R^2/(4*ε))
  let g (v : ℝ) := E*Real.exp (-(2*ε)⁻¹*v^2)
  let D := {v : ℝ | R≤|v|}
  have h2 : 0<(2*ε)⁻¹ := by positivity
  have hg : Integrable g := (integrable_exp_neg_mul_sq h2).const_mul E
  have hbound (v : ℝ) (hv : R≤|v|) :
      ‖(density ε v:ℂ)*(prefactor (s+I*v)/prefactor s)‖ ≤ g v := by
    rw [norm_mul, Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<density ε v from Real.exp_pos _)]
    apply (mul_le_mul_of_nonneg_left (prefactor_vertical_ratio hs v) (Real.exp_nonneg _)).trans
    unfold g E
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    have hR0 : 0≤R := by linarith
    have hv2 := mul_le_mul_of_nonneg_right (hR.trans hv) (abs_nonneg v)
    have hr2 := mul_self_le_mul_self hR0 hv
    simp only [← sq, sq_abs] at hr2
    have hvv : |v| * |v|=v^2 := by rw [← sq,sq_abs]
    rw [hvv] at hv2
    field_simp [he]
    nlinarith
  have hD : MeasurableSet D := by unfold D; measurability
  have hh : ‖∫ v in D, (density ε v:ℂ)*(prefactor (s+I*v)/prefactor s)‖ ≤ ∫ v in D, g v := by
    apply norm_integral_le_of_norm_le hg.integrableOn
    filter_upwards [ae_restrict_mem (μ := volume) hD] with v hv
    exact hbound v hv
  apply hh.trans
  apply (setIntegral_le_integral hg (ae_of_all _ (fun v => show 0≤g v from by unfold g E; positivity))).trans_eq
  rw [show (∫ v : ℝ, g v) = E * (∫ v : ℝ, Real.exp (-(2*ε)⁻¹*v^2)) by exact integral_const_mul ..,
    integral_gaussian]
  congr 2
  field_simp

end Newman

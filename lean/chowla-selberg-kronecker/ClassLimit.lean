import KroneckerLimit
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.NumberField.DedekindZeta

open Filter Real
open scoped Topology UpperHalfPlane BigOperators
namespace KroneckerClass

noncomputable def etaHeight (τ : ℍ) : ℝ := log (√τ.im * ‖ModularForm.eta τ‖^2)

theorem class_sum_finite_part {ι : Type*} [Fintype ι] (τ : ι → ℍ) :
    Tendsto (fun s : ℝ ↦ (∑ c, KroneckerLimit.epsteinZeta (τ c) s) -
      (Fintype.card ι : ℝ)*π/(s-1)) (𝓝[>] 1)
      (𝓝 (2*π*(Fintype.card ι*(eulerMascheroniConstant-log 2) - ∑ c, etaHeight (τ c)))) := by
  have H := tendsto_finsetSum Finset.univ (fun c _ ↦ KroneckerLimit.kronecker_first_limit (τ c))
  convert H using 1
  · ext s
    simp [Finset.sum_sub_distrib, nsmul_eq_mul]; ring
  · congr 1
    simp only [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, etaHeight]
    ring

private theorem finite_part_product {F : ℂ → ℂ} {F' : ℂ} (hd : HasDerivAt F F' 1) :
    Tendsto (fun s : ℝ ↦ riemannZeta s * F s - F 1/((s:ℂ)-1))
      (𝓝[>] 1) (𝓝 ((eulerMascheroniConstant:ℂ)*F 1 + F')) := by
  have ht : Tendsto (fun s : ℝ ↦ (s:ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using (Complex.continuous_ofReal.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact show (s:ℂ) ≠ 1 by exact_mod_cast (Set.mem_Ioi.mp hs).ne'
  have hcont := hd.continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)
  have h := (ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right.mul hcont).add
    (hd.tendsto_slope.comp ht)
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  simp only [Function.comp_apply, slope_def_field]
  ring

/-- Comparison after the two arithmetic decompositions. The residue is deduced as well. -/
theorem compare_class_sum {ι : Type*} [Fintype ι] (τ : ι → ℍ)
    {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hχ : χ ≠ 1)
    (A w : ℝ) (hA : 0 < A) (hw : 0 < w)
    (heq : ∀ᶠ s : ℝ in 𝓝[>] 1, ((∑ c, KroneckerLimit.epsteinZeta (τ c) s : ℝ) : ℂ) =
      riemannZeta s * (w * (A:ℂ)^(s:ℂ) * χ.LFunction s)) :
    χ.LFunction 1 = (Fintype.card ι : ℂ)*π/(w*A) ∧
    ((∑ c, etaHeight (τ c) : ℝ) : ℂ) = (Fintype.card ι:ℂ)/2 *
      ((eulerMascheroniConstant:ℂ) - 2*(Real.log 2 : ℂ) - (Real.log A:ℂ) -
        deriv χ.LFunction 1 / χ.LFunction 1) := by
  let F (z : ℂ) := w * (A:ℂ)^z * χ.LFunction z
  have ha : (A:ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hw' : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast pi_ne_zero
  have hL := (χ.differentiableAt_LFunction 1 (.inr hχ)).hasDerivAt
  have hpow := (hasDerivAt_id (1:ℂ)).const_cpow (c := (A:ℂ)) (Or.inl ha)
  have hd : HasDerivAt F (w*A*((Real.log A:ℂ)*χ.LFunction 1 + deriv χ.LFunction 1)) 1 := by
    apply ((hpow.const_mul (w:ℂ)).mul hL).congr_deriv
    simp [← Complex.ofReal_log hA.le]; ring
  have hp := finite_part_product hd
  have he := (Complex.continuous_ofReal.tendsto _).comp (class_sum_finite_part τ)
  let R : ℂ := Fintype.card ι * π
  have hdiff := (hp.sub he).congr' (f₂ := fun s : ℝ ↦ (R - F 1) / ((s:ℂ)-1)) (by
    filter_upwards [heq] with s hs
    simp only [Function.comp_apply, Complex.ofReal_sub, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_one]
    rw [hs]; dsimp [R,F]; ring)
  have ht : Tendsto (fun s : ℝ ↦ (s:ℂ)-1) (𝓝[>] 1) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).sub_const 1).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hr : R = F 1 := by
    have hh := hdiff.mul ht
    simp only [mul_zero] at hh
    have hc : Tendsto (fun _ : ℝ ↦ R - F 1) (𝓝[>] 1) (𝓝 0) := by
      refine hh.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr (by exact_mod_cast (Set.mem_Ioi.mp hs).ne'))
    exact sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hc)
  have hl0 := χ.LFunction_ne_zero_of_one_le_re (.inl hχ) (s := 1) (by simp)
  have hr' : (Fintype.card ι:ℂ)*π = w*A*χ.LFunction 1 := by simpa [F,R] using hr
  refine ⟨(eq_div_iff (mul_ne_zero hw' ha)).mpr (by rw [hr']; ring), ?_⟩
  have H := tendsto_nhds_unique_of_eventuallyEq hp he (by
    filter_upwards [heq] with s hs
    simp only [Function.comp_apply, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_mul, Complex.ofReal_natCast, hs]
    rw [← hr])
  simp only [F, Complex.cpow_one, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_ofNat,
    Complex.ofReal_natCast] at H
  field_simp [hl0]
  linear_combination (norm := (field_simp [hπ]; ring)) (χ.LFunction 1 / (π : ℂ)) * H +
    ((eulerMascheroniConstant:ℂ)*χ.LFunction 1 + (log A:ℂ)*χ.LFunction 1 +
      deriv χ.LFunction 1) / π * hr'

end KroneckerClass

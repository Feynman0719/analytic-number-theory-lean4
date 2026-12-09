import LandauContinuation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Complex Filter Set MeasureTheory ProbabilityTheory
open scoped Topology ENNReal
namespace OneSided
noncomputable section
def laplace (E : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ v : ℝ in Ioi 0, (E v:ℂ)*Complex.exp ((1-s)*v)

structure IsPolar (E : ℝ → ℝ) (r : ℂ → ℂ) : Prop where
  measurable : Measurable E
  growth : ∃ C : ℝ, ∀ v ≥ 0, |E v| ≤ C*Real.exp v
  continuation : ∃ F : ℂ → ℂ, (∀ s : ℂ, 2 < s.re → F s = laplace E s) ∧
    ∀ a : ℂ, 0 < a.re → PrincipalPart F a (r a)

private theorem global_bound {E : ℝ → ℝ} {β C : ℝ} (hC : ∀ v ≥ 0, |E v| ≤ C*Real.exp v)
    (h : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β-1)*v)) :
    ∃ K : ℝ, ∀ v ≥ 0, E v * Real.exp v ≤ K * Real.exp (β*v) := by
  obtain ⟨t,ht⟩ := eventually_atTop.1 h
  refine ⟨max 1 (|C| *Real.exp (|2-β| *|t|)), fun v hv ↦ ?_⟩
  by_cases vt : t ≤ v
  · calc
      _ ≤ Real.exp ((β-1)*v)*Real.exp v := mul_le_mul_of_nonneg_right (ht v vt) (Real.exp_pos _).le
      _ = 1*Real.exp (β*v) := by rw [← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left ..) (Real.exp_pos _).le
  · have hh : (2-β)*v ≤ |2-β| *|t| := mul_le_mul (le_abs_self _) ((le_of_not_ge vt).trans (le_abs_self _)) hv (abs_nonneg _)
    calc
      _ ≤ (|C| *Real.exp v)*Real.exp v := mul_le_mul_of_nonneg_right
        (((le_abs_self _).trans (hC v hv)).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le)) (Real.exp_pos _).le
      _ = (|C| *Real.exp ((2-β)*v))*Real.exp (β*v) := by simp only [mul_assoc,← Real.exp_add]; ring_nf
      _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hh)
        (abs_nonneg _)).trans (le_max_right ..)) (Real.exp_pos _).le

private theorem kernel_int {E : ℝ → ℝ} {C : ℝ} (hm : Measurable E) (hC : ∀ v ≥ 0, |E v| ≤ C*Real.exp v)
    {z : ℂ} (hz : z.re < -2) : IntegrableOn (fun v : ℝ ↦ (E v:ℂ)*Complex.exp ((1+z)*v)) (Ioi 0) := by
  apply ((integrableOn_exp_mul_Ioi (a := 2+z.re) (by linarith) 0).const_mul C).mono'
    (by fun_prop)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with v hv
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_exp,mul_re,ofReal_re,ofReal_im,mul_zero,sub_zero,add_re,one_re]
  calc
    _ ≤ (C*Real.exp v)*Real.exp ((1+z.re)*v) := mul_le_mul_of_nonneg_right (hC v (le_of_lt hv)) (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc,← Real.exp_add]; ring_nf

private theorem singular_coeff_zero {F G : ℂ → ℂ} {a r : ℂ} (h : PrincipalPart F a r)
    (hg : AnalyticAt ℂ G a) (he : F =ᶠ[𝓝[≠] a] G) : r = 0 := by
  obtain ⟨g,hg',eq⟩ := h
  have L := ((continuousAt_id.sub_const a).mul (hg.continuousAt.sub hg'.continuousAt)).mono_left
    (nhdsWithin_le_nhds (s := {a}ᶜ))
  have e : (fun z : ℂ ↦ (z-a)*(G z-g z)) =ᶠ[𝓝[≠] a] fun _ ↦ r := by
    filter_upwards [he,eq,self_mem_nhdsWithin] with z hz hz' hza
    rw [← hz,hz',add_sub_cancel_right,mul_div_cancel₀ _ (sub_ne_zero.mpr hza)]
  exact tendsto_nhds_unique (l := 𝓝[≠] a) tendsto_const_nhds (by simpa [id_eq] using L.congr' e)

theorem IsPolar.landau {E : ℝ → ℝ} {r : ℂ → ℂ} (h : IsPolar E r) {β : ℝ} (hβ : 0<β)
    (hb : ∀ᶠ v : ℝ in atTop, E v ≤ Real.exp ((β-1)*v))
    (hr : ∀ x : ℝ, β<x → 0 ≤ (r x).re) {ρ : ℂ} (hρ : β<ρ.re) : r ρ = 0 := by
  obtain ⟨hm,⟨C,hC⟩,F,hF,hP⟩ := h
  obtain ⟨K,hK⟩ := global_bound hC hb
  let B := fun v : ℝ ↦ K*Real.exp (β*v) - E v*Real.exp v
  let μ := (volume.restrict (Ioi (0:ℝ))).withDensity (fun v ↦ ENNReal.ofReal (B v))
  have bm : Measurable B := by dsimp [B]; fun_prop
  have bp : ∀ᵐ v ∂volume.restrict (Ioi (0:ℝ)), 0 ≤ B v :=
    (ae_restrict_mem measurableSet_Ioi).mono fun v hv ↦ sub_nonneg.mpr (hK v (le_of_lt hv))
  let P := fun z : ℂ ↦ -(K:ℂ)/(β+z) - F (-z)
  let k := min (-β) (-2)
  have ker (z : ℂ) (hv : ℝ) (h0 : 0 ≤ B hv) :
      (ENNReal.ofReal (B hv)).toReal • Complex.exp (z*hv) =
      (K:ℂ)*Complex.exp (((β:ℂ)+z)*hv) - (E hv:ℂ)*Complex.exp ((1+z)*hv) := by
    rw [ENNReal.toReal_ofReal h0,Complex.real_smul]; dsimp [B]; push_cast
    rw [add_mul,add_mul,Complex.exp_add,Complex.exp_add,one_mul]; ring
  have hzint (z : ℂ) (hz : z.re < k) :
      Integrable (fun v : ℝ ↦ Complex.exp (z*v)) μ := by
    apply (integrable_withDensity_iff_integrable_smul' bm.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).mpr
    have A := (integrableOn_exp_mul_complex_Ioi (a := (β:ℂ)+z) (by
      simp only [add_re,ofReal_re]; have := hz.trans_le (min_le_left ..); linarith) 0).const_mul (K:ℂ)
    exact (A.sub (kernel_int hm hC (hz.trans_le (min_le_right ..)))).congr (bp.mono fun v hv ↦ (ker z v hv).symm)
  have start (x : ℝ) (hx : x<k) : x ∈ integrableExpSet id μ := by
    change Integrable (fun v : ℝ ↦ Real.exp (x*v)) μ
    have H := (hzint x hx).norm
    simpa only [Complex.norm_exp,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero] using H
  have eq (z : ℂ) (hz : z.re < k) : P z = complexMGF id μ z := by
    have ha : ((β:ℂ)+z).re < 0 := by simp only [add_re,ofReal_re]; have := hz.trans_le (min_le_left ..); linarith
    rw [complexMGF,integral_withDensity_eq_integral_toReal_smul bm.ennreal_ofReal (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    simp only [id_eq]
    rw [integral_congr_ae (bp.mono (ker z)),integral_sub ((integrableOn_exp_mul_complex_Ioi ha 0).const_mul (K:ℂ))
      (kernel_int hm hC (hz.trans_le (min_le_right ..))),integral_const_mul,integral_exp_mul_complex_Ioi ha]
    dsimp [P]; rw [hF _ (by rw [neg_re]; have := hz.trans_le (min_le_right ..); linarith)]
    simp only [laplace,sub_neg_eq_add,mul_zero,Complex.exp_zero]; ring
  have pp (z : ℂ) (hz : z.re < -β) : PrincipalPart P z (r (-z)) := by
    obtain ⟨g,hg,he⟩ := hP (-z) (by rw [neg_re]; linarith)
    have hden : (β:ℂ)+z ≠ 0 := fun e ↦ by have := congrArg re e; simp at this; linarith
    refine ⟨fun t ↦ -(K:ℂ)/(β+t)-g (-t),(analyticAt_const.div (analyticAt_const.add analyticAt_id) hden).sub
      (hg.comp (analyticAt_id.neg)),?_⟩
    have hn := (hasDerivAt_id' z).neg.tendsto_nhdsNE (by norm_num)
    filter_upwards [he.comp_tendsto hn] with y hy
    have hy' : F (-y) = r (-z)/(-y - -z)+g (-y) := hy
    dsimp [P]; rw [hy',show -y - -z = -(y-z) by ring,div_neg]; ring
  have Xnn : ∀ᵐ v ∂μ, 0 ≤ id v := (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem (μ := volume) measurableSet_Ioi).mono fun _ hv ↦ le_of_lt hv)
  have all := measure_landau (F := P) (r := fun z ↦ r (-z)) measurable_id Xnn start
    (fun z hz _ ↦ eq z hz) pp (fun x hx ↦ by simpa using hr (-x) (by linarith))
  have hi {x : ℝ} (hx : x < -β) : x ∈ interior (integrableExpSet id μ) :=
    mem_interior_iff_mem_nhds.mpr (mem_of_superset (Iio_mem_nhds hx) fun _ hy ↦ all _ hy)
  let a := k-1
  have ak : a<k := by dsimp [a]; linarith
  have H := germ_identity (convex_halfSpace_re_lt (-β)).isPreconnected (a := (a:ℂ))
    (z := -ρ) (ak.trans_le (min_le_left ..)) (show (-ρ).re < -β by simpa)
    (fun z hz ↦ (pp z hz).meromorphicAt) (fun z hz ↦ (analyticAt_complexMGF (hi hz)).meromorphicAt)
    ((continuous_re.continuousAt.eventually (eventually_lt_nhds ak)).mono (fun z hz ↦ eq z hz) |>.filter_mono nhdsWithin_le_nhds)
  simpa using singular_coeff_zero (pp (-ρ) (by simpa)) (analyticAt_complexMGF (hi (by simpa))) H
end
end OneSided

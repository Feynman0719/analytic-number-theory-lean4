import LandauMoments
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Meromorphic.Order
open Complex Filter Set MeasureTheory ProbabilityTheory
open scoped Topology
namespace OneSided

/-- A local Laurent expansion through its constant and higher terms. -/
def PrincipalPart (F : ℂ → ℂ) (a r : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g a ∧ F =ᶠ[𝓝[≠] a] fun z ↦ r/(z-a)+g z

theorem PrincipalPart.meromorphicAt {F : ℂ → ℂ} {a r : ℂ} (h : PrincipalPart F a r) :
    MeromorphicAt F a := by
  obtain ⟨g,hg,he⟩ := h
  have hm : MeromorphicAt (fun z : ℂ ↦ r/(z-a)) a := by fun_prop
  exact (hm.add hg.meromorphicAt).congr he.symm

theorem germ_identity {F G : ℂ → ℂ} {U : Set ℂ} (hU : IsPreconnected U)
    {a z : ℂ} (ha : a ∈ U) (hz : z ∈ U) (hf : MeromorphicOn F U) (hg : MeromorphicOn G U)
    (he : F =ᶠ[𝓝[≠] a] G) : F =ᶠ[𝓝[≠] z] G := by
  have H := (hf.sub hg).meromorphicOrderAt_eq_top_of_isPreconnected hU ha hz
  simpa [meromorphicOrderAt_eq_top_iff,Filter.EventuallyEq,sub_eq_zero] using
    H (meromorphicOrderAt_eq_top_iff.mpr (he.mono fun _ h ↦ sub_eq_zero.mpr h))

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

private theorem int_lower (hX : Measurable X) (hn : ∀ᵐ u ∂μ, 0 ≤ X u)
    {a b : ℝ} (hb : b ∈ integrableExpSet X μ) (h : a ≤ b) : a ∈ integrableExpSet X μ :=
  hb.mono' (Real.measurable_exp.comp (measurable_const.mul hX)).aestronglyMeasurable <|
    hn.mono fun _ hu ↦ by simpa [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] using (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h hu))

theorem measure_landau {F r : ℂ → ℂ} {b k : ℝ}
    (hX : Measurable X) (hn : ∀ᵐ u ∂μ, 0 ≤ X u)
    (hstart : ∀ x < k, x ∈ integrableExpSet X μ)
    (he : ∀ z : ℂ, z.re < k → z.re < b → F z = complexMGF X μ z)
    (hp : ∀ z : ℂ, z.re < b → PrincipalPart F z (r z))
    (hr : ∀ x : ℝ, x < b → 0 ≤ (r x).re) :
    ∀ x < b, x ∈ integrableExpSet X μ := by
  intro x hx
  by_contra hx'
  let S := integrableExpSet X μ
  let c := sSup S
  have bb : x ∈ upperBounds S := fun y hy ↦ le_of_not_gt (fun h ↦ hx' (int_lower hX hn hy h.le))
  have ne : S.Nonempty := ⟨k-1,hstart _ (by linarith)⟩
  have hc : c ≤ x := csSup_le ne bb
  have hc' := hc.trans_lt hx
  have hi {y : ℝ} (hy : y<c) : y ∈ interior S := by
    apply mem_interior_iff_mem_nhds.mpr
    obtain ⟨t,ht,hyt⟩ := exists_lt_of_lt_csSup ne hy
    exact mem_of_superset (Iio_mem_nhds hyt) fun _ hu ↦ int_lower hX hn ht (le_of_lt hu)
  let a : ℝ := min c k - 1
  have ac : a<c := by dsimp [a]; linarith [min_le_left c k]
  have ak : a<k := by dsimp [a]; linarith [min_le_right c k]
  have H (z : ℂ) (hz : z.re<c) : F =ᶠ[𝓝[≠] z] complexMGF X μ := by
    apply germ_identity (convex_halfSpace_re_lt c).isPreconnected (a := (a:ℂ)) ac hz
      (fun y hy ↦ (hp y (lt_trans hy hc')).meromorphicAt)
      (fun y hy ↦ (analyticAt_complexMGF (hi hy)).meromorphicAt)
    apply Filter.Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [continuous_re.continuousAt.eventually (eventually_lt_nhds ak),
      continuous_re.continuousAt.eventually (eventually_lt_nhds (ac.trans hc'))] with y hy hy'
    exact he y hy hy'
  obtain ⟨g,hg,heq⟩ := hp c hc'
  obtain ⟨R,hR,ball⟩ := Metric.mem_nhds_iff.mp <|
    hg.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp heq)
  have eqG {z : ℂ} (hz : z ∈ Metric.ball (c:ℂ) R) (hz' : z.re<c) :
      r c/(z-c)+g z = complexMGF X μ z := by
    have hne : z ≠ (c:ℂ) := fun e ↦ hz'.ne (by rw [e]; rfl)
    have hreg : ContinuousAt (fun y : ℂ ↦ r c/(y-c)+g y) z :=
      (continuousAt_const.div (continuousAt_id.sub_const _) (sub_ne_zero.mpr hne)).add (ball hz).1.continuousAt
    apply tendsto_nhds_unique (l := 𝓝[≠] z) (hreg.tendsto.mono_left nhdsWithin_le_nhds)
    apply ((analyticAt_complexMGF (hi hz')).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [(H z hz'),mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hz),
      mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hne)] with y ey hy hy'
    exact ey.symm.trans ((ball hy).2 hy')
  have hlim : Tendsto (fun t : ℝ ↦ ((t:ℂ)-c)*complexMGF X μ t) (𝓝[<] c) (𝓝 (r c)) := by
    have ht : Tendsto ((↑) : ℝ → ℂ) (𝓝[<] c) (𝓝 (c:ℂ)) := continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have h := (tendsto_const_nhds (x := r c)).add ((ht.sub_const (c:ℂ)).mul (hg.continuousAt.tendsto.comp ht))
    apply (show Tendsto (fun t : ℝ ↦ r c + ((t:ℂ)-c)*g t) (𝓝[<] c) (𝓝 (r c)) by simpa using h).congr'
    filter_upwards [ht.eventually (Metric.ball_mem_nhds _ hR),self_mem_nhdsWithin] with t htb htc
    have hnz : (t:ℂ)-(c:ℂ) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_lt htc))
    rw [← eqG htb htc,mul_add,mul_div_cancel₀ _ hnz]
  have hzero : r c = 0 := by
    apply Complex.ext
    · apply le_antisymm _ (hr c hc')
      apply le_of_tendsto (continuous_re.continuousAt.tendsto.comp hlim)
      filter_upwards [self_mem_nhdsWithin] with t ht
      simp only [Function.comp_apply,complexMGF_ofReal,← ofReal_sub,← ofReal_mul,ofReal_re]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_lt ht)) mgf_nonneg
    · apply tendsto_nhds_unique (continuous_im.continuousAt.tendsto.comp hlim)
      simp [Function.comp_def,complexMGF_ofReal,← ofReal_sub,← ofReal_mul]
  let y := c-R/4
  have hy : y<c := by dsimp [y]; linarith
  have dcy : dist (y:ℂ) (c:ℂ) = R/4 := by
    rw [Complex.dist_eq,← ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_neg (sub_neg.mpr hy)]; dsimp [y]; ring
  have sub : Metric.ball (y:ℂ) (3*R/4) ⊆ Metric.ball (c:ℂ) R := by
    intro z hz; have := dist_triangle z (y:ℂ) (c:ℂ)
    rw [Metric.mem_ball] at hz ⊢; linarith
  have mem := integrableExp_of_taylor hX hn (hi hy) (show 0 ≤ R/2 by positivity)
    (show R/2 < 3*R/4 by linarith) (fun z hz ↦ (ball (sub hz)).1.differentiableAt.differentiableWithinAt) (by
      filter_upwards [Metric.ball_mem_nhds (y:ℂ) (show 0<3*R/4 by positivity),
        continuous_re.continuousAt.eventually (eventually_lt_nhds hy)] with z hz hz'
      simpa [hzero] using eqG (sub hz) hz')
  have := le_csSup (s := S) ⟨x,bb⟩ mem
  change y+R/2 ≤ c at this
  dsimp [y] at this; linarith
end OneSided

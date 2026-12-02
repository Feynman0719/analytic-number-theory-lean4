import XiLine
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section
open Set Filter Metric Complex
open scoped Topology
namespace Newman

theorem zeros_in_fixed_disk {f : ℂ → ℂ} {F : ℕ → ℂ → ℂ} {c a : ℂ}
    (hf : Differentiable ℂ f) (hF : ∀ j, Differentiable ℂ (F j))
    (hconv : TendstoLocallyUniformly F f atTop) (hzero : f c=0) (ha : f a≠0) :
    ∃ r : ℝ, 0<r ∧ ∀ᶠ j in atTop, ∃ z ∈ closedBall c r, F j z=0 := by
  have hn : ∀ᶠ z in 𝓝[≠] c, f z≠0 := by
    by_contra! h
    have eqn := (Complex.analyticOnNhd_univ_iff_differentiable.mpr hf).eqOn_zero_of_preconnected_of_frequently_eq_zero
      isPreconnected_univ (mem_univ c) h
    exact ha (eqn (mem_univ a))
  obtain ⟨ρ,hρ,hball⟩ := Metric.mem_nhdsWithin_iff.mp hn
  let r := ρ/2
  have hr : 0<r := by dsimp [r]; linarith
  have hs := (isCompact_sphere c r).exists_isMinOn (NormedSpace.sphere_nonempty.mpr hr.le)
    hf.continuous.norm.continuousOn
  obtain ⟨u,hu,hm⟩ := hs
  have hu0 : f u≠0 := by
    apply hball
    exact ⟨by rw [mem_ball,mem_sphere.mp hu]; dsimp [r]; linarith,ne_of_mem_sphere hu hr.ne'⟩
  let m := ‖f u‖
  have hm0 : 0<m := norm_pos_iff.mpr hu0
  have hs' := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_closedBall c r)).mp
    (hconv.tendstoLocallyUniformlyOn (s := closedBall c r))
  refine ⟨r,hr,?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hs' (m/4) (by linarith)] with j hj
  by_contra! hnone
  have hbd (z : ℂ) (hz : z ∈ sphere c r) : m/2 ≤ ‖F j z‖ := by
    have diff := hj z (sphere_subset_closedBall hz)
    have hle : m≤‖f z‖ := hm hz
    linarith [norm_sub_norm_le (f z) (F j z),dist_eq_norm (f z) (F j z)]
  have hdc : DiffContOnCl ℂ (fun z => (F j z)⁻¹) (ball c r) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball c hr.ne']
    exact (hF j).differentiableOn.inv hnone
  have hinv := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball (x := c) (r := r)) hdc
    (C := (m/2)⁻¹) (fun z hz => by
      rw [frontier_ball c hr.ne'] at hz
      rw [norm_inv]
      exact inv_anti₀ (by linarith) (hbd z hz))
    (subset_closure (mem_ball_self hr))
  rw [norm_inv] at hinv
  have hcne := hnone c (mem_closedBall_self hr.le)
  have hlo : m/2≤‖F j c‖ := (inv_le_inv₀ (norm_pos_iff.mpr hcne) (by linarith)).mp hinv
  have hc := hj c (mem_closedBall_self hr.le)
  rw [hzero,dist_zero_left] at hc
  linarith

end Newman

import GaussianLine

noncomputable section
open MeasureTheory Complex Real Set Filter
open scoped Topology
namespace Newman

theorem xi_line_bound (s : ℂ) : ∃ C : ℝ, ∀ v : ℝ, ‖xi (s+I*v)‖ ≤ C := by
  let z := -2*I*(s-1/2)
  let a := |z.im|
  refine ⟨8*∫ u in Ioi (0:ℝ), ‖Phi u * Real.exp (a*u)‖, fun v => ?_⟩
  have harg : -2*I*(s+I*v-1/2) = z+2*v := by
    dsimp [z]; ring_nf; simp [I_sq]
  rw [← time_zero_xi, harg, norm_mul]
  norm_num only [Complex.norm_ofNat]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold H
  apply norm_integral_le_of_norm_le (integrable_phi_exp a).norm
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
  simpa [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), a,
    abs_of_pos (show 0<u from hu)] using
    mul_le_mul_of_nonneg_left (norm_cos_bound ((z+2*v)*u)) (abs_nonneg (Phi u))

theorem X_entire {ε : ℝ} (he : 0<ε) : Differentiable ℂ (X ε) := by
  have eqn : X ε = fun s => 8*H (-ε) (-2*I*(s-1/2)) := funext (fun s => (heat_xi he s).symm)
  rw [eqn]
  have h := heat_entire (neg_nonpos.mpr he.le)
  fun_prop

private theorem real_tilt {ε : ℝ} (s : ℂ) (y : ℝ) :
    X ε (s+I*y) = (Real.sqrt (π*ε) : ℂ)⁻¹ * Complex.exp (-(y:ℂ)^2/ε) *
      lineIntegral ε (fun v => xi (s+I*v)) (2*y/ε) := by
  unfold X lineIntegral
  rw [mul_assoc]
  congr 1
  rw [← integral_const_mul]
  let f (v : ℝ) := Complex.exp (-(y:ℂ)^2/ε) *
    ((density ε v : ℂ)*xi (s+I*v)*Complex.exp ((2*y/ε)*v))
  change _ = ∫ v : ℝ, f v
  rw [← integral_add_right_eq_self f y]
  apply integral_congr_ae
  filter_upwards with v
  unfold f density
  push_cast
  rw [show s+I*(v+y:ℂ) = s+I*y+I*v by ring]
  rw [show Complex.exp (-(y:ℂ)^2/ε) *
      (Complex.exp (-((v:ℂ)+y)^2/ε) * xi (s+I*y+I*v) * Complex.exp (2*y/ε*(v+y))) =
      Complex.exp (-(y:ℂ)^2/ε - ((v:ℂ)+y)^2/ε + 2*y/ε*(v+y)) * xi (s+I*y+I*v) by
        rw [Complex.exp_add,sub_eq_add_neg,Complex.exp_add]; ring]
  congr 2
  ring

theorem X_gaussian_line {ε : ℝ} (he : 0<ε) (s w : ℂ) :
    X ε (s+I*w) = (Real.sqrt (π*ε) : ℂ)⁻¹ * Complex.exp (-w^2/ε) *
      lineIntegral ε (fun v => xi (s+I*v)) (2*w/ε) := by
  obtain ⟨C,h⟩ := xi_line_bound s
  have hmeas : Measurable (fun v : ℝ => xi (s+I*v)) :=
    (xi_entire.continuous.comp (by fun_prop : Continuous (fun v : ℝ => s+I*v))).measurable
  have hd := line_entire he hmeas (C := C) (b := 0) (by simpa using h)
  let f (k : ℂ) := X ε (s+I*k)
  let g (k : ℂ) := (Real.sqrt (π*ε) : ℂ)⁻¹*Complex.exp (-k^2/ε) *
    lineIntegral ε (fun v => xi (s+I*v)) (2*k/ε)
  have hf : Differentiable ℂ f := by dsimp [f]; have := X_entire he; fun_prop
  have hg : Differentiable ℂ g := by dsimp [g]; fun_prop
  have freq : ∃ᶠ k in 𝓝[≠] (0:ℂ), f k = g k := by
    intro hn
    obtain ⟨r,hr,hh⟩ := Metric.mem_nhdsWithin_iff.mp hn
    have hpos : 0<r/2 := by linarith
    let k : ℂ := (r/2 : ℝ)
    have hk : k ∈ Metric.ball (0:ℂ) r := by
      rw [Metric.mem_ball,dist_zero_right]
      change ‖((r/2 : ℝ) : ℂ)‖ < r
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos]
      linarith
    have hnz : k ≠ 0 := by dsimp only [k]; exact_mod_cast hpos.ne'
    exact hh ⟨hk,hnz⟩ (real_tilt s (r/2))
  exact congrFun ((Complex.analyticOnNhd_univ_iff_differentiable.mpr hf).eq_of_frequently_eq
    (Complex.analyticOnNhd_univ_iff_differentiable.mpr hg) freq) w

end Newman

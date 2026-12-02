import DetectorEdges
noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory Filter
open scoped Topology Interval
namespace Ingham

/-- The right vertical log integral is bounded absolutely and uniformly in both heights
and the cutoff. Cauchy-Goursat moves it into the half-plane of absolute convergence. -/
theorem detector_vertical_error (X : ℕ) {H T : ℝ} (hHT : H ≤ T) :
    |∫ t in H..T, Real.log ‖detector (mollifier X) (4+t*I)‖| ≤ 2/Real.log 2+1 := by
  let L := Real.log 2
  have hL : 0 < L := Real.log_pos (by norm_num)
  let b := 4+(T-H)/L
  have hb : 4 ≤ b := by dsimp [b]; linarith [div_nonneg (sub_nonneg.mpr hHT) hL.le]
  let F := fun s : ℂ => Complex.log (detector (mollifier X) s)
  have diff {s : ℂ} (hs : 4 ≤ s.re) : DifferentiableAt ℂ F s := by
    have hn : s ≠ 1 := by intro h; simp [h] at hs
    have Z := analyticOn_riemannZeta s hn
    have M := mollifier_analytic X s
    have hd : AnalyticAt ℂ (detector (mollifier X)) s :=
      Z.mul (M.mul (analyticAt_const.sub (Z.mul M)))
    apply (Complex.differentiableAt_log (Or.inl (by linarith [(detector_log_decay X hs).1]))).comp s hd.differentiableAt
  have eq := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F ⟨4,H⟩ ⟨b,T⟩
    (fun p hp => (diff (show 4 ≤ p.re from ((uIcc_of_le hb) ▸ hp.1 : p.re ∈ Icc 4 b).1)).differentiableWithinAt)
  let hor := fun t : ℝ => ∫ x in (4:ℝ)..b, F (x+t*I)
  let ver := fun x : ℝ => ∫ t in H..T, F (x+t*I)
  change hor H - hor T + I * ver b - I * ver 4 = 0 at eq
  have hc : Continuous decay := by unfold decay; fun_prop
  have boundHor (t : ℝ) : ‖hor t‖ ≤ 1/L := by
    have hint : IntervalIntegrable (fun x : ℝ => F (x+t*I)) volume 4 b := by
      apply ContinuousOn.intervalIntegrable
      intro x hx
      rw [uIcc_of_le hb] at hx
      exact (diff (by simpa using hx.1 : 4 ≤ (x+t*I : ℂ).re)).continuousAt.comp_continuousWithinAt (f := fun y : ℝ => (y:ℂ)+t*I) (by fun_prop)
    have hdiff (x : ℝ) : HasDerivAt (fun u => -decay u / L) (decay x) x := by
      have h := (((hasDerivAt_id x).sub_const 4).neg.mul_const L).exp.neg.div_const L
      convert h using 1
      dsimp [decay,L,id]
      field_simp
      rfl
    calc
      ‖hor t‖ ≤ ∫ x in (4:ℝ)..b, ‖F (x+t*I)‖ := intervalIntegral.norm_integral_le_integral_norm hb
      _ ≤ ∫ x in (4:ℝ)..b, decay x := intervalIntegral.integral_mono_on hb hint.norm
        (hc.intervalIntegrable _ _) (fun x hx => by simpa [F] using (detector_log_decay X (by simpa using hx.1 : 4 ≤ (x+t*I : ℂ).re)).2)
      _ = -decay b/L - (-decay 4/L) := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ => hdiff x) (hc.intervalIntegrable _ _)
      _ ≤ 1/L := by
        have h : decay 4 = 1 := by simp [decay]
        rw [h,neg_div,neg_div,neg_sub_neg]
        exact sub_le_self _ (div_nonneg (Real.exp_nonneg _) hL.le)
  have boundVer : ‖ver b‖ ≤ 1 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := H) (b := T) (C := decay b)
      (f := fun t : ℝ => F (b+t*I)) (fun t _ => by simpa [F] using (detector_log_decay X (by simpa using hb : 4 ≤ (b+t*I : ℂ).re)).2)
    have hd : decay b = (Real.exp (T-H))⁻¹ := by
      unfold decay
      rw [show -(b-4)*Real.log 2 = -(T-H) by dsimp [b,L]; field_simp; ring, Real.exp_neg]
    rw [hd,abs_of_nonneg (sub_nonneg.mpr hHT)] at h
    apply h.trans
    rw [inv_mul_eq_div,div_le_one (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (T-H)]
  have vbound : ‖ver 4‖ ≤ 2/L+1 := by
    have h := sub_eq_zero.mp eq
    calc
      ‖ver 4‖ = ‖I * ver 4‖ := by simp
      _ = ‖hor H - hor T + I * ver b‖ := by rw [h]
      _ ≤ ‖hor H-hor T‖ + ‖I*ver b‖ := norm_add_le .. 
      _ ≤ _ := by simp; rw [show 2/L = 1/L+1/L by ring]; linarith [norm_sub_le (hor H) (hor T),boundHor H,boundHor T]
  have hint : IntervalIntegrable (fun t : ℝ => F (4+t*I)) volume H T := by
    apply ContinuousOn.intervalIntegrable
    intro t _
    exact (diff (by simp : 4 ≤ (4+t*I:ℂ).re)).continuousAt.comp_continuousWithinAt (f := fun y : ℝ => 4+(y:ℂ)*I) (by fun_prop)
  have he : (∫ t in H..T, Real.log ‖detector (mollifier X) (4+t*I)‖) = (ver 4).re := by
    simpa [ver,F,Complex.log_re] using reCLM.intervalIntegral_comp_comm hint
  exact he ▸ (abs_re_le_norm (ver 4)).trans vbound

/-- Littlewood's counting bound with only the left vertical integral remaining. -/
theorem ingham_left_integral (X : ℕ) {a σ T : ℝ} (ha : 1/2 ≤ a) (has : a ≤ σ) (hs : σ ≤ 1) (hT : 2 ≤ T) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), 2*Real.pi*((σ-(a-e))*(zeroCount σ T : ℝ)) ≤
      (∫ t in e..(T+e), Real.log ‖detector (mollifier X) ((a-e:ℝ)+t*I)‖) +
      (2/Real.log 2+1) +
      (2*Real.log (100*(10+(T+e))^6*(1+X)^2)/Real.log (30/29)+3)*Real.pi*(4-(a-e)) := by
  filter_upwards [ingham_rectangle X ha has hs hT] with e h
  have hv := detector_vertical_error X (show e ≤ T+e by linarith)
  linarith [(abs_le.mp hv).1]

end Ingham

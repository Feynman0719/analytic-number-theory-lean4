import DigammaLimit

noncomputable section
open Complex Real MeasureTheory Set Filter
open scoped Topology Interval
namespace Newman

private theorem cell {w : ℂ} (hw : 0 < w.re) :
    ‖w⁻¹ - (Complex.log (w+1)-Complex.log w)‖ ≤ 1/‖w‖^2 := by
  have hw0 : w≠0 := by rintro rfl; simp at hw
  have hn (x : ℝ) (h : 0≤x) : w+(x:ℂ)≠0 := by
    intro hz
    have q := congrArg Complex.re hz
    simp at q
    linarith
  have hi : IntervalIntegrable (fun x : ℝ => (w+(x:ℂ))⁻¹) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀ (by fun_prop)
    intro x hx
    exact hn x (by simpa using hx.1)
  have hlog := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x : ℝ => Complex.log (w+x))
    (a := 0) (b := 1) (by
      intro x hx
      have hx' : 0≤x := by simpa using hx.1
      have hsl : w+(x:ℂ) ∈ Complex.slitPlane := Or.inl (by simp; linarith)
      simpa using ((Complex.hasDerivAt_log hsl).comp (x:ℂ) ((hasDerivAt_id' (x:ℂ)).const_add w)).comp_ofReal) hi
  simp only [Complex.ofReal_one,Complex.ofReal_zero,add_zero] at hlog
  have hconst : (∫ _ : ℝ in 0..1, w⁻¹) = w⁻¹ := by simp
  rw [← hlog,← hconst,← intervalIntegral.integral_sub intervalIntegrable_const hi]
  convert intervalIntegral.norm_integral_le_of_norm_le_const (C := 1/‖w‖^2) (fun x hx => ?_) using 1
  · simp
  · rw [uIoc_of_le zero_le_one] at hx
    have hx0 := hx.1.le
    have hwx := hn x hx0
    have hm : ‖w‖ ≤ ‖w+x‖ := by
      have h1 := Complex.sq_norm_sub_sq_re w
      have h2 := Complex.sq_norm_sub_sq_re (w+x)
      simp only [Complex.add_re,Complex.ofReal_re,Complex.add_im,Complex.ofReal_im,add_zero] at h2
      nlinarith [mul_nonneg hw.le hx0,norm_nonneg w,norm_nonneg (w+x),sq_nonneg x]
    rw [show w⁻¹-(w+(x:ℂ))⁻¹ = (x:ℂ)/(w*(w+x)) by field_simp; ring]
    rw [norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx0]
    apply div_le_div₀ (by positivity) hx.2 (by positivity : 0<‖w‖^2)
    simpa only [pow_two] using mul_le_mul_of_nonneg_left hm (norm_nonneg w)

private theorem increment {z : ℂ} (hz : 0<z.re) (hr : 1≤‖z‖) (k : ℕ) :
    ‖(z+k)⁻¹ - (Complex.log (z+k+1)-Complex.log (z+k))‖ ≤
    4*(1/(‖z‖+k)-1/(‖z‖+k+1)) := by
  have hpos : 0 < (z+(k:ℂ)).re := by simp; positivity
  apply (cell hpos).trans
  let A := ‖z‖+k
  have ha : 1≤A := by dsimp [A]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnorm : A^2 ≤ 2*‖z+k‖^2 := by
    have eq1 := Complex.sq_norm_sub_sq_re z
    have eq2 := Complex.sq_norm_sub_sq_re (z+k)
    simp only [Complex.add_re,Complex.natCast_re,Complex.add_im,Complex.natCast_im,add_zero] at eq2
    dsimp [A]
    nlinarith [sq_nonneg (‖z‖-(k:ℝ)),mul_nonneg hz.le (Nat.cast_nonneg (α := ℝ) k)]
  have hne : (z+(k:ℂ))≠0 := by intro h; rw [h] at hpos; simp at hpos
  have hab : 0<A := by linarith
  change _ ≤ 4*(1/A-1/(A+1))
  rw [show 1/A - 1/(A+1) = 1/(A*(A+1)) by field_simp; ring]
  have ha1 : 0<A+1 := by positivity
  field_simp [sq_pos_of_pos (norm_pos_iff.mpr hne),hab,ha1]
  nlinarith [sq_nonneg (A-1)]

private theorem partial_error {z : ℂ} (hz : 0<z.re) (hr : 1≤‖z‖) (N : ℕ) :
    ‖(∑ k ∈ Finset.range N, (z+k)⁻¹) - (Complex.log (z+N)-Complex.log z)‖ ≤
      4*(1/‖z‖-1/(‖z‖+N)) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ,← add_assoc]
    apply (le_of_eq ?_).trans ((norm_add_le _ _).trans ((add_le_add ih (increment hz hr n)).trans_eq ?_))
    · congr 1
      ring
    · push_cast; ring

private theorem log_endpoint (z : ℂ) (hz : 0<z.re) :
    Tendsto (fun n : ℕ => Complex.log (z+(n+1:ℕ))-Complex.log (n:ℂ)) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ => ((n:ℂ)⁻¹)) atTop (𝓝 0) := by
    simpa only [Function.comp_def,← Complex.ofReal_inv, ← Complex.ofReal_natCast,Complex.ofReal_zero] using
      (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  have h1 : Tendsto (fun n : ℕ => 1+(z+1)*(n:ℂ)⁻¹) atTop (𝓝 1) := by simpa using h0.const_mul (z+1) |>.const_add 1
  have hh := (continuousAt_clog (x := 1) (by simp)).tendsto.comp h1
  apply (show Tendsto _ _ (𝓝 (0:ℂ)) from by simpa [Function.comp_def] using hh).congr'
  filter_upwards [eventually_ne_atTop (0:ℕ)] with n hn
  have hp : (0:ℝ)<n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hx : (1+(z+1)*(n:ℂ)⁻¹) ≠ 0 := by
    intro h
    have h' := congrArg (fun a : ℂ => a*(n:ℂ)) h
    have hn' : (n:ℂ)≠0 := Nat.cast_ne_zero.mpr hn
    simp [add_mul,hn'] at h'
    have q := congrArg Complex.re h'
    simp at q
    linarith
  rw [show z+(↑(n+1:ℕ):ℂ) = (1+(z+1)*(n:ℂ)⁻¹)*(n:ℝ) by
    push_cast; field_simp; ring, Complex.log_mul_ofReal _ hp _ hx, Complex.natCast_log]
  ring

theorem digamma_log_bound {z : ℂ} (hz : 0<z.re) (hr : 1≤‖z‖) :
    ‖Complex.digamma z-Complex.log z‖ ≤ 4/‖z‖ := by
  have h := ((digamma_euler_limit hz).add (log_endpoint z hz)).sub_const (Complex.log z)
  simp only [add_zero] at h
  apply le_of_tendsto h.norm
  filter_upwards with n
  have h' := partial_error hz hr (n+1)
  rw [show (Complex.log (n:ℂ) - ∑ j ∈ Finset.range (n+1), (z+j)⁻¹) +
      (Complex.log (z+↑(n+1:ℕ))-Complex.log n)-Complex.log z =
    -((∑ j ∈ Finset.range (n+1), (z+j)⁻¹) - (Complex.log (z+↑(n+1:ℕ))-Complex.log z)) by ring, norm_neg]
  apply h'.trans
  rw [show 4/‖z‖ = 4*(1/‖z‖) by ring]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by norm_num)

end Newman

import MR5Mertens
noncomputable section
set_option autoImplicit false
open Complex Filter Set MeasureTheory
namespace MR2016
private def poleWave (u s : ℝ) := residue 0 u * Complex.exp (I*u*s)
private lemma pole_factor (u s : ℝ) : (Real.exp (-s):ℂ)*residue s u = poleWave u s := by
  simp only [poleWave,residue,kernel,Complex.ofReal_exp,Complex.ofReal_zero,zero_mul,add_zero]
  calc
    _ = (2*(Real.pi:ℂ)/gaussConst)*(Complex.exp (-(s:ℂ))*
        Complex.exp ((1+↑u*I)^2+↑s*(1+↑u*I))) := by push_cast; ring
    _ = _ := by rw [←Complex.exp_add,show -(s:ℂ)+((1+↑u*I)^2+↑s*(1+↑u*I)) =
        (1+↑u*I)^2+I*u*s by ring,Complex.exp_add]; ring

private lemma wave_int (u a b : ℝ) (hu : u≠0) :
    ‖∫ s in a..b, poleWave u s‖ ≤ 2*poleSize 0/|u| := by
  have un := hu
  have nrm (x : ℝ) : ‖Complex.exp (I*↑u*x)‖=1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re,Complex.mul_im]
  have hsep : ‖I*(u:ℂ)‖=|u| := by simp
  simp only [poleWave,intervalIntegral.integral_const_mul,
    integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr un)),norm_mul,norm_div]
  have bd := norm_sub_le (Complex.exp (I*u*b)) (Complex.exp (I*u*a))
  rw [nrm,nrm] at bd
  have p : 0≤poleSize 0 := by unfold poleSize; positivity
  have rp : ‖residue 0 u‖ ≤ poleSize 0 := by
    rw [residue_norm]; exact mul_le_of_le_one_right p (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
  have hdiv : ‖Complex.exp (I*u*b)-Complex.exp (I*u*a)‖ / ‖I*(u:ℂ)‖ ≤ 2/|u| := by rw [hsep]; exact div_le_div_of_nonneg_right (by linarith) (abs_nonneg _)
  rw [norm_mul] at hdiv
  apply (mul_le_mul rp hdiv (by positivity) p).trans_eq
  ring

/-- A sharp Mangoldt reciprocal sum, including both moving endpoints. -/
theorem sharp_vk_nonzero : ∃ a C : ℝ, 0<a ∧ a≤1/8 ∧ 0<C ∧
    ∀ U lo hi u : ℝ, 1≤U → 0≤lo → lo≤hi → u≠0 → |u|≤U/2 →
    ‖fullSharp u lo hi‖ ≤ (endpointCost+2*poleSize 0/|u|+(hi-lo)*localError a C U lo hi)/mollMass := by
  obtain ⟨a,C,ha,h8,hC,est⟩ := residue_error
  refine ⟨a,C,ha,h8,hC,?_⟩
  intro U lo hi u hU hlo hh hu hu'
  have hc : Continuous (poleWave u) := by unfold poleWave; fun_prop
  have hn : IntervalIntegrable (normalized u) volume lo hi := (normalized_cont (b := hi) hlo u).intervalIntegrable_of_Icc hh
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := lo) (b := hi)
    (f := fun s => normalized u s-poleWave u s) (C := localError a C U lo hi) (fun s hs => by
      rw [uIoc_of_le hh] at hs
      rw [normalized,←pole_factor,←mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_left (est U s u hU (hlo.trans hs.1.le) hu') (Real.exp_pos _).le).trans
        (local_error_le ha hC hU hs.1.le hs.2))
  rw [intervalIntegral.integral_sub hn (hc.intervalIntegrable ..), abs_of_nonneg (sub_nonneg.mpr hh)] at hnorm
  rw [le_div_iff₀ mollMass_pos,mul_comm,←abs_of_pos mollMass_pos,←Real.norm_eq_abs,
    ←Complex.norm_real,←norm_mul]
  have e1 := unsmooth u lo hi hlo hh
  rw [norm_sub_rev] at e1
  have e2 := wave_int u lo hi hu
  have tri (x y z : ℂ) : ‖x‖ ≤ ‖x-y‖+‖y-z‖+‖z‖ := by
    calc
      _ = ‖(x-y)+(y-z)+z‖ := by congr 1; ring
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith [tri ((mollMass:ℂ)*fullSharp u lo hi) (∫ s in lo..hi, normalized u s) (∫ s in lo..hi, poleWave u s)]

end MR2016

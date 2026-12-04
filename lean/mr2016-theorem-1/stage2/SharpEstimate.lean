import SharpBlock

noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory
namespace MR2016

def localError (a C U lo hi : ℝ) :=
  let d := a/vkDen U
  let M := d⁻¹+stripBound C U
  (Real.exp ((1-d)^2-d*lo)*M*Real.sqrt Real.pi +
    2*(Real.exp (4+hi-U^2/4)*M)*(1+d) +
    Real.exp (4+hi-U^2/8)*mass*Real.sqrt (Real.pi/(1/2)))/‖gaussConst‖

lemma local_error_le {a C U lo hi s : ℝ} (ha : 0<a) (hc : 0<C) (hU : 1≤U)
    (hs : lo ≤ s) (hs' : s≤hi) :
    Real.exp (-s)*vkError a C U s ≤ localError a C U lo hi := by
  let d := a/vkDen U
  let M := d⁻¹+stripBound C U
  have den := one_le_vkDen (by linarith : 0≤U)
  have dp : 0<d := div_pos ha (by linarith)
  have mp : 0≤M := by
    have hl := Real.log_nonneg (by linarith : 1≤U+2); dsimp [M,stripBound]; positivity
  have hm : 0 ≤ mass := tsum_nonneg fun _ => norm_nonneg _
  let L := Real.sqrt Real.pi
  let T := Real.sqrt (Real.pi/(1/2))
  change Real.exp (-s)*((Real.exp ((1-d)^2+s*(1-d))*M*L+2*(Real.exp (4+s*2-U^2/4)*M)*(1+d)+
    Real.exp (4+s*2-U^2/8)*mass*T)/‖gaussConst‖) ≤
    (Real.exp ((1-d)^2-d*lo)*M*L+2*(Real.exp (4+hi-U^2/4)*M)*(1+d)+
    Real.exp (4+hi-U^2/8)*mass*T)/‖gaussConst‖
  rw [←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  calc
    _ = (Real.exp (-s)*Real.exp ((1-d)^2+s*(1-d)))*M*L +
          2*((Real.exp (-s)*Real.exp (4+s*2-U^2/4))*M)*(1+d) +
          (Real.exp (-s)*Real.exp (4+s*2-U^2/8))*mass*T := by ring
    _ ≤ _ := by
      simp only [←Real.exp_add]
      gcongr <;> nlinarith [mul_le_mul_of_nonneg_left hs dp.le]

private def poleWave (u s : ℝ) := residue 0 u * Complex.exp (I*u*s)
private lemma pole_factor (u s : ℝ) : (Real.exp (-s):ℂ)*residue s u = poleWave u s := by
  simp only [poleWave,residue,kernel,Complex.ofReal_exp,Complex.ofReal_zero,zero_mul,add_zero]
  calc
    _ = (2*(Real.pi:ℂ)/gaussConst)*(Complex.exp (-(s:ℂ))*
        Complex.exp ((1+↑u*I)^2+↑s*(1+↑u*I))) := by push_cast; ring
    _ = _ := by rw [←Complex.exp_add,show -(s:ℂ)+((1+↑u*I)^2+↑s*(1+↑u*I)) =
        (1+↑u*I)^2+I*u*s by ring,Complex.exp_add]; ring

private lemma wave_int (u a b : ℝ) (hu : 1≤|u|) :
    ‖∫ s in a..b, poleWave u s‖ ≤ 2*poleSize 0 := by
  have un : u≠0 := fun h => by norm_num [h] at hu
  have nrm (x : ℝ) : ‖Complex.exp (I*↑u*x)‖=1 := by
    rw [Complex.norm_exp]; simp [Complex.mul_re,Complex.mul_im]
  have hsep : 1≤‖I*(u:ℂ)‖ := by simpa using hu
  simp only [poleWave,intervalIntegral.integral_const_mul,
    integral_exp_mul_complex (mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr un)),norm_mul,norm_div]
  have bd := norm_sub_le (Complex.exp (I*u*b)) (Complex.exp (I*u*a))
  rw [nrm,nrm] at bd
  have p : 0≤poleSize 0 := by unfold poleSize; positivity
  have rp : ‖residue 0 u‖ ≤ poleSize 0 := by
    rw [residue_norm]; exact mul_le_of_le_one_right p (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg u]))
  have hdiv : ‖Complex.exp (I*u*b)-Complex.exp (I*u*a)‖ / ‖I*(u:ℂ)‖ ≤ 2 :=
    (div_le_self (norm_nonneg _) hsep).trans (by linarith)
  rw [mul_comm 2]
  simpa only [norm_mul] using mul_le_mul rp hdiv (by positivity) p

/-- A sharp Mangoldt reciprocal sum, including both moving endpoints. -/
theorem sharp_vk : ∃ a C : ℝ, 0<a ∧ a≤1/8 ∧ 0<C ∧
    ∀ U lo hi u : ℝ, 1≤U → 0≤lo → lo≤hi → 1≤|u| → |u|≤U/2 →
    ‖fullSharp u lo hi‖ ≤ (endpointCost+2*poleSize 0+(hi-lo)*localError a C U lo hi)/mollMass := by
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

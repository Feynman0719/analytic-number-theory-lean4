import MR5LogWindow

noncomputable section
set_option autoImplicit false
open Set MeasureTheory Complex
namespace MR2016

def spectral (t : ℝ) : ℂ := 1+(t:ℂ)*I

lemma spectral_ne (t : ℝ) : spectral t≠0 := by
  intro h; have r := congrArg Complex.re h; simp [spectral] at r

lemma exp_spectral (t u : ℝ) : Complex.exp (spectral t*(u:ℂ))=(Real.exp u:ℂ)*oscillation t (-u) := by
  unfold spectral oscillation; rw [Complex.ofReal_exp,←Complex.exp_add]; congr 1; push_cast; ring

def averageMultiplier (r t : ℝ) := transfer r t / spectral t

lemma multiplier_integral (r t : ℝ) : averageMultiplier r t =
    (∫ u in (0:ℝ)..r, Complex.exp (spectral t*(u:ℂ)))/((Real.exp r-1:ℝ):ℂ) := by
  rw [integral_exp_mul_complex (spectral_ne t),exp_spectral t r]; simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero]
  unfold averageMultiplier transfer; ring

lemma exponential_norm (t u : ℝ) : ‖Complex.exp (spectral t*(u:ℂ))‖=Real.exp u := by
  rw [Complex.norm_exp]; congr 1; simp [spectral,Complex.mul_re,Complex.add_re]

lemma multiplier_bounds (r t : ℝ) (rp : 0<r) :
    ‖averageMultiplier r t‖ ≤ 1 ∧ ‖averageMultiplier r t-1‖ ≤ |t| *r := by
  have den : 0<Real.exp r-1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr rp)
  let f := fun u : ℝ => Complex.exp (spectral t*(u:ℂ))
  let g := fun u : ℝ => (Real.exp u:ℂ)
  have fc : Continuous f := by dsimp [f]; fun_prop
  have gc : Continuous g := by dsimp [g]; fun_prop
  have gi : (∫ u in (0:ℝ)..r,g u)=((Real.exp r-1:ℝ):ℂ) := by dsimp [g]; rw [intervalIntegral.integral_ofReal,integral_exp,Real.exp_zero]
  have base := intervalIntegral.norm_integral_le_integral_norm (μ := volume) (f := f) rp.le
  have fn : (fun u => ‖f u‖)=Real.exp := funext fun u => exponential_norm t u
  rw [fn,integral_exp,Real.exp_zero] at base
  have dn : ‖((Real.exp r-1:ℝ):ℂ)‖=Real.exp r-1 := by rw [Complex.norm_real,Real.norm_of_nonneg den.le]
  rw [multiplier_integral]; refine ⟨?_,?_⟩
  · rw [norm_div,dn,div_le_one den]; exact base
  · have nz : ((Real.exp r-1:ℝ):ℂ)≠0 := Complex.ofReal_ne_zero.mpr den.ne'
    change ‖(∫ u in (0:ℝ)..r,f u)/_ -1‖≤_
    rw [div_sub_one nz,←gi,←intervalIntegral.integral_sub (fc.intervalIntegrable (μ := volume) 0 r) (gc.intervalIntegrable _ _),gi,norm_div,dn,div_le_iff₀ den]
    calc
      _ ≤ ∫ u in (0:ℝ)..r, ‖f u-g u‖ := intervalIntegral.norm_integral_le_integral_norm rp.le
      _ ≤ ∫ u in (0:ℝ)..r, (|t| *r)*Real.exp u := by
        apply intervalIntegral.integral_mono_on rp.le (((fc.sub gc).norm).intervalIntegrable _ _) ((continuous_const.mul Real.continuous_exp).intervalIntegrable _ _)
        intro u hu
        have normOsc : ‖oscillation t (-u)-1‖≤|t*u| := by
          unfold oscillation; rw [show ((-(t*(-u)):ℝ):ℂ)*I=I*((t*u:ℝ):ℂ) by push_cast; ring]
          exact Real.norm_exp_I_mul_ofReal_sub_one_le
        have bd : |t*u|≤|t| *r := by rw [abs_mul,abs_of_nonneg hu.1]; exact mul_le_mul_of_nonneg_left hu.2 (abs_nonneg _)
        change ‖Complex.exp (spectral t*(u:ℂ))-(Real.exp u:ℂ)‖ ≤ (|t| *r)*Real.exp u
        rw [exp_spectral,show (Real.exp u:ℂ)*oscillation t (-u)-(Real.exp u:ℂ)=(Real.exp u:ℂ)*(oscillation t (-u)-1) by ring,norm_mul,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,mul_comm]
        exact mul_le_mul_of_nonneg_right (normOsc.trans bd) (Real.exp_pos _).le
      _ = _ := by rw [intervalIntegral.integral_const_mul,integral_exp,Real.exp_zero]

end MR2016

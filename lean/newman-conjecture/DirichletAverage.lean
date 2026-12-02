import HeatBridge
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

noncomputable section
open Real Complex MeasureTheory Set
namespace Newman

def prefactor (s : ℂ) := s*(s-1)*Gammaℝ s/2
def B (ε : ℝ) (s : ℂ) := (Real.sqrt (π*ε) : ℂ)⁻¹ *
  ∫ v : ℝ, (density ε v : ℂ)*prefactor (s+I*v)

theorem gamma_vertical_bound {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Complex.Gamma_eq_integral hz,Real.Gamma_eq_integral hz,Complex.GammaIntegral]
  apply (norm_integral_le_integral_norm _).trans_eq
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [norm_mul, Complex.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos (show 0<x from hx)]
  simp

private def envelope (ε : ℝ) (s : ℂ) (v : ℝ) :=
  ((‖s‖+1)^2+v^2) * density ε v * ((π : ℝ)^(-s.re/2)*Real.Gamma (s.re/2))

private theorem envelope_int {ε : ℝ} (he : 0 < ε) (s : ℂ) : Integrable (envelope ε s) := by
  have h0 := integrable_exp_neg_mul_sq (inv_pos.mpr he)
  have h2 := integrable_rpow_mul_exp_neg_mul_sq (inv_pos.mpr he) (s := (2:ℝ)) (by norm_num)
  simp only [Real.rpow_two] at h2
  apply (((h0.const_mul ((‖s‖+1)^2)).add h2).mul_const ((π:ℝ)^(-s.re/2)*Real.Gamma (s.re/2))).congr
  filter_upwards with v
  simp only [envelope,density,Pi.add_apply]
  rw [show -v^2/ε = -ε⁻¹*v^2 by ring]
  ring

private theorem bound_prefactor {s : ℂ} (hs : 0 < s.re) (ε v : ℝ) :
    ‖(density ε v : ℂ)*prefactor (s+I*v)‖ ≤ envelope ε s v := by
  let w := s+I*v
  have hr : w.re = s.re := by simp [w]
  have hg := gamma_vertical_bound (z := w/2) (by simpa [hr] using half_pos hs)
  have hc : ‖Gammaℝ w‖ ≤ (π:ℝ)^(-s.re/2)*Real.Gamma (s.re/2) := by
    rw [Gammaℝ_def,norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    simp only [neg_div,Complex.neg_re,Complex.div_ofNat_re,hr] at *
    exact mul_le_mul_of_nonneg_left hg (Real.rpow_nonneg Real.pi_pos.le _)
  have hw : ‖w‖ ≤ ‖s‖+|v| := by simpa [w, norm_mul,Real.norm_eq_abs] using norm_add_le s (I*v)
  have hw' : ‖w-1‖ ≤ ‖s‖+|v|+1 := by linarith [norm_sub_le w 1, norm_one (α := ℂ)]
  have hp : ‖w‖*‖w-1‖ ≤ 2*((‖s‖+1)^2+v^2) := by
    have hh := mul_le_mul hw hw' (norm_nonneg _) (by positivity)
    nlinarith [sq_nonneg (‖s‖+1-|v|),sq_abs v,abs_nonneg v,norm_nonneg s]
  change ‖(density ε v : ℂ)*prefactor w‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0 < density ε v from Real.exp_pos _)]
  simp only [prefactor,norm_div,norm_mul,Complex.norm_ofNat]
  unfold envelope
  have hprod := mul_le_mul hp hc (norm_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left hprod (show 0 ≤ density ε v from (Real.exp_pos _).le)]

private theorem meas_prefactor {s : ℂ} (hs : 0 < s.re) :
    Continuous (fun v : ℝ => prefactor (s+I*v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have hw : 0 < ((s+I*v)/2).re := by simpa using half_pos hs
  have hg := Complex.continuousAt_Gamma ((s+I*v)/2) (fun n hn => by rw [hn] at hw; simp at hw; linarith)
  have contG : ContinuousAt (fun t : ℝ => Complex.Gamma ((s+I*t)/2)) v :=
    hg.comp (f := fun t : ℝ => (s+I*t)/2) (by fun_prop)
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have contP : ContinuousAt (fun t : ℝ => (π:ℂ)^(-(s+I*t)/2)) v :=
    ContinuousAt.const_cpow (by fun_prop) (Or.inl hpi)
  unfold prefactor Gammaℝ
  fun_prop

theorem prefactor_gaussian_integrable {ε : ℝ} (he : 0<ε) {s : ℂ} (hs : 0<s.re) :
    Integrable (fun v : ℝ => (density ε v : ℂ)*prefactor (s+I*v)) := by
  apply (envelope_int he s).mono' ?_ (ae_of_all _ (bound_prefactor hs ε))
  exact ((by unfold density; fun_prop : Continuous (fun v : ℝ => (density ε v : ℂ))).mul (meas_prefactor hs)).aestronglyMeasurable

def dirichletTerm (ε : ℝ) (s : ℂ) (n : ℕ) (v : ℝ) :=
  ((density ε v : ℂ)*prefactor (s+I*v))*(1 / ((n:ℂ)+1)^(s+I*v))

theorem X_dirichlet_hasSum {ε : ℝ} (he : 0<ε) {s : ℂ} (hs : 1<s.re) :
    HasSum (fun n : ℕ => (Real.sqrt (π*ε) : ℂ)⁻¹ * ∫ v : ℝ, dirichletTerm ε s n v) (X ε s) := by
  have hp := prefactor_gaussian_integrable he (zero_lt_one.trans hs)
  let a (n : ℕ) := 1/((n:ℝ)+1)^s.re
  have ha (n : ℕ) : 0 ≤ a n := by unfold a; positivity
  have hsum : Summable a := by
    apply ((Real.summable_one_div_nat_add_rpow 1 s.re).mpr hs).congr
    intro n
    rw [abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  have nt (n : ℕ) (v : ℝ) : ‖dirichletTerm ε s n v‖ = ‖(density ε v : ℂ)*prefactor (s+I*v)‖ * a n := by
    simp only [dirichletTerm,norm_mul,norm_div,norm_one,a]
    rw [← Complex.ofReal_natCast n,← Complex.ofReal_one,← Complex.ofReal_add,
      Complex.norm_cpow_eq_rpow_re_of_pos (by positivity : (0:ℝ)<n+1)]
    simp
  have ht (n : ℕ) : Integrable (dirichletTerm ε s n) := by
    apply (hp.norm.mul_const (a n)).mono' ?_ (ae_of_all _ (fun v => (nt n v).le))
    have hc := meas_prefactor (zero_lt_one.trans hs)
    have hne : (n:ℂ)+1 ≠ 0 := by exact_mod_cast (by positivity : (n:ℝ)+1 ≠ 0)
    apply AEStronglyMeasurable.mul hp.1
    apply Continuous.aestronglyMeasurable
    apply continuous_const.div
    · apply Continuous.const_cpow (by fun_prop) (Or.inl hne)
    · intro v
      simp [Complex.cpow_eq_zero_iff, hne]
  have hS := hasSum_integral_of_summable_integral_norm ht (by
    simpa only [nt,integral_mul_const] using hsum.mul_left (∫ v : ℝ, ‖(density ε v : ℂ)*prefactor (s+I*v)‖))
  convert hS.mul_left (Real.sqrt (π*ε) : ℂ)⁻¹ using 1
  unfold X
  congr 1
  apply integral_congr_ae
  filter_upwards with v
  have hw : 1 < (s+I*v).re := by simpa using hs
  rw [xi_eq_zeta hw,zeta_eq_tsum_one_div_nat_add_one_cpow hw]
  simp only [dirichletTerm,tsum_mul_left,prefactor,density]
  ring

end Newman

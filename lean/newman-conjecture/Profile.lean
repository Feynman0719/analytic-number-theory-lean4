import RelativeLimit

noncomputable section
open Set Complex Real Filter MeasureTheory
open scoped Topology
namespace Newman

def mass (n : ℕ) : ℝ := 1/((n:ℝ)+1)^2
def freq (n : ℕ) : ℝ := Real.log ((n:ℝ)+1)
def massSum := ∑' n, mass n

theorem mass_pos (n : ℕ) : 0<mass n := by unfold mass; positivity
theorem freq_nonneg (n : ℕ) : 0≤freq n := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
theorem mass_summable : Summable mass := by
  apply ((Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)).congr
  intro n
  rw [abs_of_nonneg (by positivity : (0:ℝ)≤n+1),Real.rpow_two]
  rfl

def lineTerm (n : ℕ) (v : ℝ) : ℂ := (mass n:ℂ)*Complex.exp (-I*v*freq n)

theorem lineTerm_norm (n : ℕ) (v : ℝ) : ‖lineTerm n v‖ = mass n := by
  simp [lineTerm,Complex.norm_exp,Complex.mul_re,Real.norm_eq_abs,abs_of_pos (mass_pos n)]

theorem lineTerm_sum (v : ℝ) : (∑' n, lineTerm n v)=riemannZeta (linePoint v) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (show 1<(linePoint v).re by norm_num [linePoint])]
  congr 1
  ext1 n
  have hl := Complex.ofReal_log (show 0≤(n:ℝ)+1 by positivity)
  push_cast at hl
  have hn : (n:ℂ)+1≠0 := by exact_mod_cast (by positivity : (n:ℝ)+1≠0)
  rw [linePoint,Complex.cpow_add _ _ hn]
  rw [show ((n:ℂ)+1)^(2:ℂ) = ((n:ℂ)+1)^2 from Complex.cpow_natCast _ 2]
  simp only [one_div,mul_inv_rev,Complex.cpow_def_of_ne_zero hn,← Complex.exp_neg]
  rw [← hl]
  unfold lineTerm freq mass
  push_cast
  ring_nf

theorem zeta_line_bound (v : ℝ) : ‖riemannZeta (linePoint v)‖ ≤ massSum := by
  rw [← lineTerm_sum]
  have hs : Summable (fun n => ‖lineTerm n v‖) := by simpa only [lineTerm_norm] using mass_summable
  simpa only [lineTerm_norm,massSum] using norm_tsum_le_tsum_norm hs

theorem zeta_line_cont : Continuous (fun v => riemannZeta (linePoint v)) := by
  apply continuous_iff_continuousAt.mpr
  intro v
  have h : linePoint v ≠ 1 := by intro he; have := congrArg Complex.re he; norm_num [linePoint] at this
  exact (differentiableAt_riemannZeta h).continuousAt.comp (by unfold linePoint; fun_prop)

def weight (ε : ℝ) (z : ℂ) := (Real.sqrt (π*ε):ℂ)⁻¹*Complex.exp (z^2/ε)
def tilt (ε : ℝ) (z : ℂ) := -2*I*z/ε
def profile (ε : ℝ) (z : ℂ) := weight ε z *
  lineIntegral ε (fun v => riemannZeta (linePoint v)) (tilt ε z)
def coeff (ε : ℝ) (z : ℂ) (n : ℕ) := (mass n:ℂ)*
  Complex.exp (-(ε:ℂ)*(freq n:ℂ)^2/4-z*freq n)

theorem profile_entire {ε : ℝ} (he : 0<ε) : Differentiable ℂ (profile ε) := by
  have hd := line_entire he zeta_line_cont.measurable (C := massSum) (b := 0) (by simpa using zeta_line_bound)
  unfold profile weight tilt
  fun_prop

theorem profile_series {ε : ℝ} (he : 0<ε) (z : ℂ) :
    HasSum (coeff ε z) (profile ε z) := by
  let k := tilt ε z
  let F (n : ℕ) (v : ℝ) := (density ε v:ℂ)*lineTerm n v*Complex.exp (k*v)
  let base (v : ℝ) := (density ε v:ℂ)*(1:ℂ)*Complex.exp (k*v)
  have hb : Integrable base := line_integrable he measurable_const (f := fun _ => (1:ℂ))
    (C := 1) (b := 0) (by simp) k
  have hf (n : ℕ) : Integrable (F n) := line_integrable he (by unfold lineTerm; fun_prop)
    (C := mass n) (b := 0) (by simp [lineTerm_norm]) k
  have hnorm (n : ℕ) (v : ℝ) : ‖F n v‖ = ‖base v‖ * mass n := by
    simp only [F,base,norm_mul,lineTerm_norm,mul_one]; ring
  have hs := hasSum_integral_of_summable_integral_norm hf (by
    simpa only [hnorm,integral_mul_const] using mass_summable.mul_left (∫ v : ℝ, ‖base v‖))
  have hs' := hs.mul_left (weight ε z)
  have hsum (v : ℝ) : (∑' n, F n v) = (density ε v:ℂ)*riemannZeta (linePoint v)*Complex.exp (k*v) := by
    simp only [F,tsum_mul_right,tsum_mul_left,lineTerm_sum]
  simp_rw [hsum] at hs'
  apply hs'.congr_fun
  intro n
  let U := -((freq n:ℝ):ℂ)-2*z/ε
  have ha (v : ℝ) : F n v = (mass n:ℂ)*((density ε v:ℂ)*Complex.exp (I*v*U)) := by
    dsimp [F,lineTerm,U,k,tilt]
    rw [show I*(v:ℂ)*(-(freq n:ℂ)-2*z/ε) = -I*v*freq n+(-2*I*z/ε)*v by ring,Complex.exp_add]
    ring
  simp_rw [ha,integral_const_mul]
  have hg := slope_gaussian he U
  unfold weight coeff
  rw [show (Real.sqrt (π*ε):ℂ)⁻¹*Complex.exp (z^2/ε)*
    ((mass n:ℂ)*(∫ v : ℝ, (density ε v:ℂ)*Complex.exp (I*v*U))) =
    (mass n:ℂ)*(Complex.exp (z^2/ε)*((Real.sqrt (π*ε):ℂ)⁻¹*
      (∫ v : ℝ, (density ε v:ℂ)*Complex.exp (I*v*U)))) by ring,hg,← Complex.exp_add]
  congr 2
  dsimp only [U]
  field_simp [show (ε:ℂ)≠0 by exact_mod_cast he.ne']
  ring

end Newman

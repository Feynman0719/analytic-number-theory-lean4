import Profile
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

noncomputable section
open MeasureTheory Filter Set Complex Real
open scoped Topology
namespace Newman

def amplitude (T v : ℝ) := relativeMode T v * riemannZeta (linePoint (T+v))
def moving (ε T : ℝ) (z : ℂ) := weight ε z * lineIntegral ε (amplitude T) (tilt ε z)

private theorem amp_cont (T : ℝ) : Continuous (amplitude T) :=
  (relativeMode_cont T).mul (zeta_line_cont.comp (continuous_const.add continuous_id))

private theorem amp_bound (T v : ℝ) : ‖amplitude T v‖ ≤ massSum*Real.exp (8*|v|) := by
  rw [amplitude,norm_mul,mul_comm massSum]
  exact mul_le_mul (relativeMode_bound T v) (zeta_line_bound _) (norm_nonneg _) (Real.exp_nonneg _)

theorem moving_entire {ε : ℝ} (he : 0<ε) (T : ℝ) : Differentiable ℂ (moving ε T) := by
  have h := line_entire he (amp_cont T).measurable (amp_bound T)
  unfold moving weight tilt
  fun_prop

theorem profile_approximation {ε : ℝ} (he : 0<ε) :
    ∃ T : ℕ → ℝ, Tendsto T atTop atTop ∧
      TendstoLocallyUniformly (fun j => moving ε (T j)) (profile ε) atTop := by
  obtain ⟨T,hT,hz⟩ := zeta_line_return
  refine ⟨T,hT,tendstoLocallyUniformly_iff_forall_tendsto.mpr (fun z => ?_)⟩
  let l := (atTop : Filter ℕ) ×ˢ 𝓝 z
  have h1 : Tendsto Prod.fst l atTop := tendsto_fst
  have h2 : Tendsto Prod.snd l (𝓝 z) := tendsto_snd
  have htilt : Continuous (tilt ε) := by unfold tilt; fun_prop
  have hw : Continuous (weight ε) := by unfold weight; fun_prop
  have hparam := (htilt.continuousAt (x := z)).tendsto.comp h2
  let K := ‖tilt ε z‖+1
  have hk : ∀ᶠ p : ℕ × ℂ in l, ‖tilt ε p.2‖ < K :=
    hparam.norm.eventually_lt_const (by dsimp [K]; linarith)
  have hAmp (v : ℝ) : Tendsto (fun p : ℕ × ℂ => amplitude (T p.1) v) l
      (𝓝 (riemannZeta (linePoint v))) := by
    simpa only [amplitude,one_mul,Function.comp_def] using
      (((relativeMode_limit v).comp hT).mul (hz v)).comp h1
  let F (p : ℕ × ℂ) (v : ℝ) := (density ε v:ℂ)*amplitude (T p.1) v*Complex.exp (tilt ε p.2*v)
  let bound (v : ℝ) := massSum*(density ε v*Real.exp ((8+K)*|v|))
  have hlim : Tendsto (fun p : ℕ × ℂ => ∫ v : ℝ, F p v) l
      (𝓝 (lineIntegral ε (fun v => riemannZeta (linePoint v)) (tilt ε z))) := by
    apply tendsto_integral_filter_of_dominated_convergence bound
    · exact .of_forall (fun p => (line_integrable he (amp_cont _).measurable (amp_bound _) _).1)
    · filter_upwards [hk] with p hp
      filter_upwards with v
      have ha : (tilt ε p.2).re*v ≤ K*|v| :=
        (le_abs_self _).trans (by rw [abs_mul]; gcongr; exact (Complex.abs_re_le_norm _).trans hp.le)
      simp only [F,norm_mul,Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos (show 0<density ε v from Real.exp_pos _)]
      have hd : 0≤density ε v := (Real.exp_pos _).le
      have hm : 0≤massSum := tsum_nonneg (fun n => (mass_pos n).le)
      calc
        _ ≤ density ε v*(massSum*Real.exp (8*|v|))*Real.exp (K*|v|) := by
          gcongr
          exact amp_bound _ _
        _ = _ := by unfold bound; rw [show (8+K)*|v|=8*|v|+K*|v| by ring,Real.exp_add]; ring
    · exact (gaussian_envelope he _).const_mul _
    · filter_upwards with v
      exact ((hAmp v).const_mul _).mul (Complex.continuous_exp.continuousAt.tendsto.comp (hparam.mul_const (v:ℂ)))
  have hmv := ((hw.continuousAt (x := z)).tendsto.comp h2).mul hlim
  exact (((profile_entire he).continuous.continuousAt.tendsto.comp h2).prodMk_nhds hmv).mono_right
    (nhds_le_uniformity _)

def center (ε T : ℝ) : ℂ := linePoint T + (ε:ℂ)*modelSlope T/2

theorem X_zero_of_moving_zero {ε T : ℝ} (he : 0<ε) {z : ℂ} (hz : moving ε T z=0) :
    X ε (center ε T+z) = 0 := by
  let w := -I*((ε:ℂ)*modelSlope T/2+z)
  have hn : (ε:ℂ)≠0 := by exact_mod_cast he.ne'
  have hp : prefactor (linePoint T)≠0 := prefactor_ne_zero (by norm_num [linePoint])
  have hw : weight ε z ≠ 0 := by
    apply mul_ne_zero _ (Complex.exp_ne_zero _)
    exact inv_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (mul_pos Real.pi_pos he)).ne')
  have hg := (mul_eq_zero.mp hz).resolve_left hw
  have harg : center ε T+z = linePoint T+I*w := by
    unfold center w
    rw [← mul_assoc]; simp; ring
  rw [harg,X_gaussian_line he]
  suffices e : lineIntegral ε (fun v => xi (linePoint T+I*v)) (2*w/ε) =
      prefactor (linePoint T)*lineIntegral ε (amplitude T) (tilt ε z) by rw [e,hg]; ring
  unfold lineIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with v
  have harg' : linePoint T+I*v = linePoint (T+v) := by simp [linePoint]; ring
  rw [harg']
  have hxi : xi (linePoint (T+v))=prefactor (linePoint (T+v))*riemannZeta (linePoint (T+v)) := by
    rw [xi_eq_zeta (by norm_num [linePoint])]; unfold prefactor; ring
  rw [hxi]
  have heq : 2*w/ε*(v:ℂ) = -I*v*modelSlope T+tilt ε z*v := by
    dsimp [w,tilt]; field_simp; ring
  rw [heq,Complex.exp_add]
  unfold amplitude relativeMode
  field_simp [hp]

end Newman

import MovingProfile
import ProfileZero
import ZeroTransfer

noncomputable section
open Complex Real Set Filter Metric
open scoped Topology
namespace Newman

theorem center_escapes {ε : ℝ} (he : 0<ε) :
    Tendsto (fun T : ℝ => (center ε T).re) atTop atTop := by
  have hnorm : Tendsto (fun t => ‖linePoint t‖) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun t => by simpa [linePoint] using Complex.im_le_norm (linePoint t))
      tendsto_id
  have hlog := Real.tendsto_log_atTop.comp (hnorm.atTop_div_const (show 0<2*π by positivity))
  have h := tendsto_atTop_add_const_left atTop 2 (((hlog.atTop_div_const (by norm_num : (0:ℝ)<2)).const_mul_atTop he).atTop_div_const (by norm_num : (0:ℝ)<2))
  simpa [center,modelSlope,Complex.mul_re,Complex.log_re,Complex.div_ofNat_re,norm_div,norm_mul,
    Real.norm_eq_abs,Real.pi_pos.le,linePoint,Function.comp_def] using h

theorem infinitely_many_nonreal_zeros (ε R : ℝ) (he : 0<ε) (hR : 0<R) :
    ∃ z : ℂ, ‖z‖ > R ∧ z.im ≠ 0 ∧ H (-ε) z = 0 := by
  obtain ⟨c,hc⟩ := profile_has_zero he
  have hn : profile ε 0≠0 := norm_pos_iff.mp (zero_lt_one.trans (profile_at_zero he))
  obtain ⟨T,hT,hconv⟩ := profile_approximation he
  obtain ⟨r,hr,hw⟩ := zeros_in_fixed_disk (profile_entire he) (fun j => moving_entire he (T j))
    hconv hc hn
  obtain ⟨j,⟨w,hw',hzero⟩,hj⟩ := (hw.and (((center_escapes he).comp hT).eventually_gt_atTop
    (R+r+‖c‖+1))).exists
  let s := center ε (T j)+w
  let z := -2*I*(s-1/2)
  have hdiff : ‖w-c‖≤r := mem_closedBall_iff_norm.mp hw'
  have hnorm : ‖w‖≤r+‖c‖ := by
    have hh := norm_add_le (w-c) c
    rw [sub_add_cancel] at hh
    linarith
  have hreal : R+1<s.re := by
    change R+1 < (center ε (T j)).re+w.re
    change R+r+‖c‖+1 < (center ε (T j)).re at hj
    linarith [(abs_le.mp (Complex.abs_re_le_norm w)).1]
  have him : z.im=1-2*s.re := by simp [z,Complex.mul_im]; ring
  have hneg : z.im < -R := by linarith
  refine ⟨z,?_,by linarith,?_⟩
  · linarith [(abs_le.mp (Complex.abs_im_le_norm z)).1]
  · have h := heat_xi he s
    have hz0 : X ε s=0 := X_zero_of_moving_zero he hzero
    rw [hz0] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)

theorem nonreal_zero_set_infinite {ε : ℝ} (he : 0<ε) :
    Set.Infinite {z : ℂ | z.im ≠ 0 ∧ H (-ε) z=0} := by
  intro hf
  obtain ⟨R,hR⟩ := hf.isBounded.subset_closedBall (0:ℂ)
  obtain ⟨z,hz,hi,hH⟩ := infinitely_many_nonreal_zeros ε (max R 1) he
    (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
  have h := hR (show z ∈ {w : ℂ | w.im ≠ 0 ∧ H (-ε) w=0} from ⟨hi,hH⟩)
  rw [mem_closedBall,dist_zero_right] at h
  exact (not_lt_of_ge (h.trans (le_max_left R 1))) hz

/-- Real times at which every zero of the de Bruijn–Newman integral is real. -/
def realZeroTimes : Set ℝ := {t | ∀ z : ℂ, H t z=0 → z.im=0}

/-- Infimum of the real-zero times for the actual de Bruijn–Newman integral. -/
def newmanConstant : ℝ := sInf realZeroTimes

theorem realZeroTimes_nonnegative {t : ℝ} (ht : t ∈ realZeroTimes) : 0≤t := by
  by_contra! h
  obtain ⟨z,_,hi,hz⟩ := infinitely_many_nonreal_zeros (-t) 1 (neg_pos.mpr h) zero_lt_one
  rw [neg_neg] at hz
  exact hi (ht z hz)

theorem threshold_nonnegative {Λ : ℝ} (h : ∀ t, Λ<t → t ∈ realZeroTimes) : 0≤Λ := by
  by_contra! hneg
  have ht := realZeroTimes_nonnegative (h (Λ/2) (by linarith))
  linarith

theorem newman_conjecture : 0 ≤ newmanConstant :=
  Real.sInf_nonneg (fun _ ht => realZeroTimes_nonnegative ht)

end Newman

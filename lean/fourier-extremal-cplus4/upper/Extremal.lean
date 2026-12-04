import Inverse
open Real MeasureTheory Set Filter FourierTransform
open scoped Topology RealInnerProductSpace
noncomputable section
namespace SplineGap
def hat (g : ℝ → ℝ) (t : ℝ) := (𝓕 (fun x => (g x:ℂ)) t).re
def mass (g : ℝ → ℝ) := ∫ x, |g x|
def outside := {t : ℝ | 1 < |t|}
def penalty (g : ℝ → ℝ) := ∫ t in outside, max (hat g t) 0
structure Admissible (g : ℝ → ℝ) : Prop where
  cont : Continuous g
  even : Function.Even g
  intg : Integrable g
  mass_pos : 0 < mass g
  tail : IntegrableOn (fun t => max (hat g t) 0) outside
def ratios : Set ℝ := {r | ∃ g : ℝ → ℝ, Admissible g ∧ r = (g 0 - 4*penalty g)/mass g}
def Cplus4 : ℝ := sSup ratios
theorem admissibleWitness : Admissible F := by
  refine ⟨F_continuous,?_,F_integrable,massPositive,?_⟩
  · intro y
    simp only [F,mul_neg,neg_mul,cos_neg]
  · have h (t : ℝ) : hat F t = W t := by rw [hat,forwardFourier,Complex.ofReal_re]
    simp_rw [h]
    exact tailIntegrable
theorem witnessMember : K/M ∈ ratios := by
  refine ⟨F,admissibleWitness,?_⟩
  simp only [K,M,mass,T,penalty,outside,hat,forwardFourier,Complex.ofReal_re]
theorem ratiosNonempty : ratios.Nonempty := ⟨_,witnessMember⟩

private def gaussian (a t : ℝ) : ℝ := exp (-a⁻¹*t^2)
private theorem gaussianLimit {f : ℝ → ℂ} (hi : Integrable f) (hc : ContinuousAt f 0) :
    Tendsto (fun a : ℝ => ∫ t, (gaussian a t:ℂ) * (𝓕 f t)) atTop (𝓝 (f 0)) := by
  apply (Real.tendsto_integral_gaussian_smul' hi hc).congr'
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with a ha
  change 0 < a at ha
  let g := fun w : ℝ => Complex.exp (-(a⁻¹:ℂ)*‖w‖^2)
  have hg : Integrable g := by
    have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := ℝ) (b := (a⁻¹:ℂ)) (by simpa [← Complex.ofReal_inv] using (inv_pos.mpr ha : 0 < a⁻¹)) 0 0
    simpa [g] using h
  have swap : (∫ t, (𝓕 g t) • f t) = ∫ t, g t • (𝓕 f t) := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hg hi)
  calc
    _ = ∫ t, (𝓕 g t) • f t := by
      apply integral_congr_ae
      filter_upwards with t
      rw [show 𝓕 g t = _ from fourier_gaussian_innerProductSpace
        (b := (a⁻¹:ℂ)) (by simpa [← Complex.ofReal_inv] using (inv_pos.mpr ha : 0 < a⁻¹)) t]
      simp
      ring_nf
      simp
    _ = _ := swap.trans (by
      apply integral_congr_ae
      filter_upwards with t
      simp [g,gaussian,smul_eq_mul,Real.norm_eq_abs,← Complex.ofReal_pow,sq_abs])

private theorem hatBound {g : ℝ → ℝ} (t : ℝ) :
    ‖𝓕 (fun x => (g x:ℂ)) t‖ ≤ mass g := by
  simpa [mass,Real.norm_eq_abs] using Real.norm_fourier_le_integral_norm (fun x => (g x:ℂ)) t
private theorem gaussWeighted {g : ℝ → ℝ} (h : Admissible g) {a : ℝ} (ha : 0<a) :
    Integrable (fun t : ℝ => (gaussian a t:ℂ) * 𝓕 (fun x => (g x:ℂ)) t) := by
  have hc : Continuous (𝓕 (fun x => (g x:ℂ))) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ h.intg.ofReal
  apply ((integrable_exp_neg_mul_sq (inv_pos.mpr ha)).ofReal (𝕜 := ℂ)).mul_bdd
    hc.aestronglyMeasurable (Filter.Eventually.of_forall fun t => hatBound t)
private theorem coreBound {g : ℝ → ℝ} (h : Admissible g) :
    g 0 ≤ 2*mass g + penalty g := by
  have hl := Complex.continuous_re.continuousAt.tendsto.comp
    (gaussianLimit h.intg.ofReal (Complex.continuous_ofReal.comp h.cont).continuousAt)
  apply le_of_tendsto hl
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with a ha
  change 0 < a at ha
  let f := fun t : ℝ => gaussian a t * hat g t
  have he (t : ℝ) : RCLike.re ((gaussian a t:ℂ) * 𝓕 (fun x => (g x:ℂ)) t) = f t := by
    change ((gaussian a t:ℂ) * _).re = _
    simp [f,hat,Complex.mul_re]
  have hf : Integrable f := by simpa only [he] using (gaussWeighted h ha).re
  change RCLike.re (∫ t, (gaussian a t:ℂ) * 𝓕 (fun x => (g x:ℂ)) t) ≤ _
  rw [←integral_re (gaussWeighted h ha)]
  simp_rw [he]
  have hs : MeasurableSet outside := isOpen_lt continuous_const continuous_abs |>.measurableSet
  rw [←integral_add_compl hs hf,add_comm]
  apply add_le_add
  · have hh : outsideᶜ = Icc (-1:ℝ) 1 := by ext x; simp [outside,abs_le]
    rw [hh]
    calc
      _ ≤ ∫ _ in Icc (-1:ℝ) 1, mass g := by
        apply setIntegral_mono_on hf.integrableOn (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc
        intro x _
        have hg : 0 ≤ gaussian a x := (exp_pos _).le
        have hg' : gaussian a x ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr ha.le)) (sq_nonneg _))
        exact (mul_le_mul_of_nonneg_left ((Complex.re_le_norm _).trans (hatBound x)) hg).trans
          ((mul_le_mul_of_nonneg_right hg' h.mass_pos.le).trans_eq (one_mul _))
      _ = _ := by simp; norm_num
  · apply setIntegral_mono_on hf.integrableOn h.tail hs
    intro x _
    have hg : 0 ≤ gaussian a x := (exp_pos _).le
    have hg' : gaussian a x ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr ha.le)) (sq_nonneg _))
    exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hg).trans
      ((mul_le_mul_of_nonneg_right hg' (le_max_right _ _)).trans_eq (one_mul _))

theorem ratiosBounded : BddAbove ratios := by
  use 2
  rintro _ ⟨g,h,rfl⟩
  apply (div_le_iff₀ h.mass_pos).2
  have hp : 0 ≤ penalty g := integral_nonneg fun x => le_max_right _ _
  linarith [coreBound h]
theorem inverseBound (hk : 0 < K) : 1/Cplus4 ≤ M/K := by
  have hm := massPositive
  have hs : K/M ≤ Cplus4 := le_csSup ratiosBounded witnessMember
  have hc := (div_pos hk hm).trans_le hs
  apply (div_le_div_iff₀ hc hk).2
  linarith [(div_le_iff₀ hm).1 hs, mul_comm Cplus4 M]
end SplineGap

import ZeroCounts
import DigammaSeries
import LeftGrowth
import StripLog
import Branch
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Boundary
import Mathlib.NumberTheory.LSeries.HardyZ
import Mathlib.Analysis.Complex.RealDeriv
noncomputable section
open Complex Filter
open scoped Topology ComplexConjugate
namespace Levinson

def line (t : ℝ) : ℂ := 1/2 + t*I
def H (s : ℂ) : ℂ := s*(s-1)*Gammaℝ s/2
def xi (s : ℂ) : ℂ := (1+s*(s-1)*completedRiemannZeta₀ s)/2
def G (L : ℝ) (s : ℂ) : ℂ := riemannZeta s / 2 + deriv xi s / (L * H s)
def V (L : ℝ) (s : ℂ) : ℂ := riemannZeta s + deriv riemannZeta s / L

theorem xi_smooth : Differentiable ℂ xi := by
  unfold xi
  have hf := differentiable_completedZeta₀
  fun_prop

theorem xi_completed {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    xi s = s*(s-1)*completedRiemannZeta s/2 := by
  rw [xi, completedRiemannZeta_eq]
  field_simp [sub_ne_zero.mpr h1.symm, h0]
  ring

theorem H_zeta {s : ℂ} (hp : 0 < s.re) (h1 : s ≠ 1) :
    H s * riemannZeta s = xi s := by
  have hz : s ≠ 0 := by intro he; simp [he] at hp
  rw [xi_completed hz h1, riemannZeta_def_of_ne_zero hz, H]
  field_simp [Gammaℝ_ne_zero_of_re_pos hp]

private theorem line_re (t : ℝ) : (line t).re = 1/2 := by simp [line]
private theorem line_nonzero (t : ℝ) : line t ≠ 0 := by
  intro e; have := line_re t; rw [e] at this; norm_num at this
private theorem line_ne_one (t : ℝ) : line t ≠ 1 := by
  intro e; have := line_re t; rw [e] at this; norm_num at this

theorem xi_real (t : ℝ) : (xi (line t)).im = 0 := by
  rw [xi_completed (line_nonzero t) (line_ne_one t)]
  have ha := completedRiemannZeta_half_add_mul_I_im t
  change (completedRiemannZeta (line t)).im = 0 at ha
  simp [Complex.mul_im, Complex.mul_re, Complex.div_ofNat_im, ha, line_re]
  ring_nf; simp

theorem deriv_xi_re (t : ℝ) : (deriv xi (line t)).re = 0 := by
  let k := fun z : ℂ ↦ 1/2 + z*I
  have dk : HasDerivAt k I (t:ℂ) := by
    simpa [k] using (((hasDerivAt_id (t:ℂ)).mul_const I).const_add (1/2:ℂ))
  have dh := (((xi_smooth (line t)).hasDerivAt.comp (t:ℂ) dk).mul_const (-I)).real_of_complex
  have he : (fun x : ℝ ↦ ((xi (k x))*(-I)).re) = fun _ ↦ 0 := by
    funext x
    simpa [Complex.mul_re,k,line] using xi_real x
  change HasDerivAt (fun x : ℝ ↦ (xi (k x) * -I).re) _ t at dh
  rw [he] at dh
  simpa [mul_assoc] using dh.unique (hasDerivAt_const t (0:ℝ))

theorem critical_phase (t L : ℝ) (hL : L ≠ 0) :
    (H (line t) * G L (line t)).re = (xi (line t)).re / 2 := by
  have hp : 0 < (line t).re := by rw [line_re]; norm_num
  have hH : H (line t) ≠ 0 := by
    unfold H
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (line_nonzero t)
      (sub_ne_zero.mpr (line_ne_one t))) (Gammaℝ_ne_zero_of_re_pos hp)) (by norm_num)
  have id : H (line t)*G L (line t) = xi (line t)/2 + deriv xi (line t)/(L:ℂ) := by
    rw [← H_zeta hp (line_ne_one t), G]
    field_simp [hH, Complex.ofReal_ne_zero.mpr hL]
  rw [id,Complex.add_re]
  simp [Complex.div_re, deriv_xi_re, Complex.normSq_apply]

private theorem H_ne {s : ℂ} (hp : 0 < s.re) (h1 : s ≠ 1) : H s ≠ 0 := by
  have h0 : s ≠ 0 := by intro e; simp [e] at hp
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h0 (sub_ne_zero.mpr h1))
    (Gammaℝ_ne_zero_of_re_pos hp)) (by norm_num)

theorem G_sub_V {s : ℂ} (hp : 0 < s.re) (h1 : s ≠ 1) {L : ℝ} (hL : L ≠ 0) :
    G L s - V L s = (deriv H s / H s - (L : ℂ)/2)*riemannZeta s/L := by
  have eqn : xi =ᶠ[𝓝 s] (fun z ↦ H z * riemannZeta z) := by
    filter_upwards [(continuous_re.tendsto s).eventually (Ioi_mem_nhds hp), eventually_ne_nhds h1]
      with z hz hz' using (H_zeta hz hz').symm
  have hg := (differentiable_Gammaℝ_inv s).inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hp))
  have hg' : DifferentiableAt ℂ Gammaℝ s := by simpa only [Pi.inv_def, inv_inv] using hg
  have hd : DifferentiableAt ℂ H s := by unfold H; fun_prop
  rw [G,V,eqn.deriv_eq,deriv_fun_mul hd (differentiableAt_riemannZeta h1)]
  field_simp [H_ne hp h1, Complex.ofReal_ne_zero.mpr hL]
  ring

/-- On the line a real scalar factor may remove common zeros before lifting a phase. -/
theorem line_phase_bound_of_real {u v : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hv : riemannZeta (line v) ≠ 0) {D : ℝ → ℝ} {phase : ℝ → ℂ}
    (hc : ContinuousOn phase (Set.Icc u v))
    (he : ∀ t ∈ Set.Icc u v, D t*(exp (phase t)).re = (xi (line t)).re / 2) :
    |(phase v).im-(phase u).im| ≤
      ((N₀ v - N₀ u : ℕ) + 1 : ℝ) * Real.pi := by
  classical
  let Z (t : ℝ) := (zerosBelow t).filter (fun z ↦ z.re = 1/2)
  let S := Z v \ Z u
  have inc : Z u ⊆ Z v := Finset.filter_subset_filter _ (zerosBelow_mono huv)
  have mass := Finset.sum_sdiff (f := analyticOrderNatAt riemannZeta) inc
  change (∑ z ∈ S, analyticOrderNatAt riemannZeta z) + N₀ u = N₀ v at mass
  have card : S.card ≤ N₀ v - N₀ u := by
    have H : ∑ z ∈ S, 1 ≤ ∑ z ∈ S, analyticOrderNatAt riemannZeta z :=
      Finset.sum_le_sum fun z hz ↦ (multiplicity_pos (Finset.mem_filter.mp
        (Finset.mem_sdiff.mp hz).1).1).1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at H
    have sum_eq := Nat.eq_sub_of_add_eq mass
    exact (show S.card ≤ _ from H).trans_eq sum_eq
  have H := Ingham.phase_oscillation hc (S.image Complex.im) (by
    intro t ht hh
    have phaseEq := he t ht
    simp [hh] at phaseEq
    have val : xi (line t) = 0 := Complex.ext (by simpa using phaseEq.symm) (by simp [xi_real])
    have hp : 0 < (line t).re := by rw [line_re]; norm_num
    have hz := (mul_eq_zero.mp ((H_zeta hp (line_ne_one t)).trans val)).resolve_left
      (H_ne hp (line_ne_one t))
    have lt : t < v := lt_of_le_of_ne ht.2 (fun e ↦ hv (e ▸ hz))
    refine Finset.mem_image.mpr ⟨line t, Finset.mem_sdiff.mpr ⟨?_,?_⟩, by simp [line]⟩
    · apply Finset.mem_filter.mpr
      refine ⟨mem_zerosBelow.mpr ⟨hz,hp,?_,?_,?_⟩,line_re _⟩
      · rw [line_re]; norm_num
      · simpa [line] using hu.trans_le ht.1
      · simpa [line] using lt
    · intro h
      have := (mem_zerosBelow.mp (Finset.mem_filter.mp h).1).2.2.2.2
      simp [line] at this
      linarith [ht.1]) (Set.left_mem_Icc.mpr huv) (Set.right_mem_Icc.mpr huv)
  have cardReal : ((S.image Complex.im).card : ℝ) ≤ (N₀ v - N₀ u : ℕ) := by
    exact_mod_cast (Finset.card_image_le (f := Complex.im) (s := S)).trans card
  exact H.trans (mul_le_mul_of_nonneg_right (add_le_add_left cardReal 1) Real.pi_pos.le)
theorem line_phase_bound {u v L : ℝ} (hu : 0 < u) (huv : u ≤ v) (hL : L ≠ 0)
    (hv : riemannZeta (line v) ≠ 0) {D : ℝ → ℝ} {phase : ℝ → ℂ}
    (hc : ContinuousOn phase (Set.Icc u v))
    (he : ∀ t ∈ Set.Icc u v, (D t : ℂ)*exp (phase t) = H (line t)*G L (line t)) :
    |(phase v).im-(phase u).im| ≤ ((N₀ v - N₀ u : ℕ) + 1 : ℝ) * Real.pi := by
  apply line_phase_bound_of_real hu huv hv (D := D) hc
  intro t ht
  simpa [mul_re] using (congrArg Complex.re (he t ht)).trans (critical_phase t L hL)
/-- Extract real zeros from an analytic arc before taking a continuous logarithm. -/
theorem real_arc_log {f : ℝ → ℂ} {u v : ℝ} (huv : u ≤ v)
    (hf : ∀ t, AnalyticAt ℝ f t) (hv : f v ≠ 0) :
    ∃ D : ℝ → ℝ, ∃ phase : ℝ → ℂ, ContinuousOn phase (Set.Icc u v) ∧
      ∀ t ∈ Set.Icc u v, (D t : ℂ) * exp (phase t) = f t := by
  let J := Set.Icc (u-1) (v+1)
  have sub {t} (ht : t ∈ Set.Icc u v) : t ∈ J :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have aj : AnalyticOnNhd ℝ f J := fun t _ ↦ hf t
  have order := aj.meromorphicOn.exists_meromorphicOrderAt_ne_top_iff_forall
    (isConnected_Icc (by linarith : u-1 ≤ v+1))
  have hvJ := sub (Set.right_mem_Icc.mpr huv)
  have ordv := (hf v).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr hv
  obtain ⟨g,hg,hn,heq⟩ := aj.meromorphicOn.extract_zeros_poles
    (order.mp ⟨⟨v,hvJ⟩, by simp [ordv]⟩)
    ((MeromorphicOn.divisor f J).finiteSupport isCompact_Icc)
  let D : ℝ → ℝ := ∏ᶠ p : ℝ, (· - p) ^ MeromorphicOn.divisor f J p
  have hD (x : ℝ) : AnalyticAt ℝ D x :=
    Function.FactorizedRational.analyticAt (MeromorphicOn.AnalyticOnNhd.divisor_nonneg aj x)
  have eqPoint {t} (ht : t ∈ Set.Icc u v) : f t = (D t : ℂ)*g t := by
    have eq := eventually_codiscreteWithin_iff_forall_eventually_nhdsNE.mp heq t (sub ht)
    have hj : J ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    have ev : f =ᶠ[𝓝[≠] t] (fun x ↦ (D x : ℂ)*g x) := by
      filter_upwards [eq, Filter.Eventually.filter_mono nhdsWithin_le_nhds hj] with x hx hx'
      exact hx hx'
    exact tendsto_nhds_unique_of_eventuallyEq (hf t).continuousAt.continuousWithinAt
      ((Complex.continuous_ofReal.continuousAt.comp (hD t).continuousAt).mul
        (hg t (sub ht)).continuousAt).continuousWithinAt ev
  let q := fun x ↦ deriv g x / g x
  have qcont : ContinuousOn q (Set.Icc u v) := fun t ht ↦
    (((hg t (sub ht)).deriv.continuousAt).div
      (hg t (sub ht)).continuousAt (hn ⟨t,sub ht⟩)).continuousWithinAt
  obtain ⟨phase,_,hphase⟩ := Ingham.edge_log_exists huv (Set.left_mem_Icc.mpr huv)
    (Complex.exp_log (hn ⟨u,sub (Set.left_mem_Icc.mpr huv)⟩))
    (Q := q) (fun x hx ↦ by simpa [q,hn ⟨x,sub hx⟩] using
      (hg x (sub hx)).differentiableAt.hasDerivAt) qcont
  exact ⟨D,phase,fun t ht ↦ (hphase t ht).1.continuousAt.continuousWithinAt,
    fun t ht ↦ (congrArg ((D t : ℂ) * ·) (hphase t ht).2).trans (eqPoint ht).symm⟩
/-- Dyadic complex Stirling estimate for the logarithmic derivative: the
coefficient of log X is one, with bounded remainder, also in imaginary part. -/
theorem digamma_block {a B : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) (hB : 0 ≤ B)
    {X : ℝ} (hX : 2 ≤ X) {z : ℂ} (hr : a ≤ z.re) (hi : X/2 ≤ |z.im|)
    (hz : ‖z‖ ≤ B*X) :
    ‖digamma z - (Real.log X : ℂ)‖ ≤ 3 + |Real.eulerMascheroniConstant| + 2*(B+1)/a := by
  let n := ⌊X⌋₊
  have hn : (n:ℝ) ≤ X := Nat.floor_le (by linarith)
  have hn' : X < (n:ℝ)+1 := Nat.lt_floor_add_one X
  have hn₁ : 1 ≤ n := (Nat.le_floor_iff (by linarith : 0 ≤ X)).mpr (by norm_num; linarith)
  have hnr : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let d (k : ℕ) := ((k:ℂ)+1)⁻¹ - (z+k)⁻¹
  have sum : HasSum d (digamma z + Real.eulerMascheroniConstant) := by
    have H := Complex.hasSum_digamma (z := z) (fun k he ↦ by
      have hi' := congrArg Complex.im he
      simp at hi'; rw [hi',abs_zero] at hi; linarith)
    simpa only [d,one_div,add_comm z] using H
  have major := (Complex.summable_one_div_natCast_add_one_sq.mul_left ((‖z‖+1)/a))
  let m (j : ℕ) : ℝ := ((‖z‖+1)/a) * (1/(((j+n:ℕ):ℝ)+1)^2)
  have sm : Summable m := (summable_nat_add_iff n).mpr major
  have term (j : ℕ) : ‖d (j+n)‖ ≤ m j := by
    simpa only [d,m,div_mul_div_comm,mul_one] using
      Complex.norm_inv_add_one_sub_inv_le ha ha1 hr le_rfl (j+n)
  have tail : ‖∑' j : ℕ, d (j+n)‖ ≤ 2*(B+1)/a := by
    calc
      _ ≤ ∑' j, ‖d (j+n)‖ := norm_tsum_le_tsum_norm ((summable_nat_add_iff n).mpr sum.summable).norm
      _ ≤ ∑' j, m j := ((summable_nat_add_iff n).mpr sum.summable).norm.tsum_le_tsum term sm
      _ = ((‖z‖+1)/a) * ∑' j : ℕ, 1/(((j+n:ℕ):ℝ)+1)^2 := tsum_mul_left ..
      _ ≤ ((‖z‖+1)/a) * (n:ℝ)⁻¹ := mul_le_mul_of_nonneg_left
        (Complex.tsum_one_div_natCast_add_add_one_sq_le hn₁) (by positivity)
      _ ≤ _ := by
        rw [← div_eq_mul_inv, div_le_iff₀ hnr, div_mul_eq_mul_div, div_le_div_iff_of_pos_right ha]
        nlinarith [mul_nonneg hB (show 0 ≤ 2*(n:ℝ)-X by linarith)]
  have head : ‖∑ j ∈ Finset.range n, (z+(j:ℂ))⁻¹‖ ≤ 2 := by
    calc
      _ ≤ ∑ j ∈ Finset.range n, ‖(z+(j:ℂ))⁻¹‖ := norm_sum_le ..
      _ ≤ ∑ _ ∈ Finset.range n, (X/2)⁻¹ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_inv]
        apply inv_anti₀ (by linarith)
        exact hi.trans (by simpa using (Complex.abs_im_le_norm (z+(j:ℂ))))
      _ ≤ 2 := by
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← div_eq_mul_inv]
        rw [div_le_iff₀ (by linarith : 0 < X/2)]
        linarith
  have harmonicErr : ‖((harmonic n : ℚ) : ℂ) - (Real.log X : ℂ)‖ ≤ 1 := by
    rw [← Complex.ofReal_ratCast, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [log_le_harmonic_floor X (by linarith)], by
      linarith [harmonic_floor_le_one_add_log X (by linarith)]⟩
  have split := sum.summable.sum_add_tsum_nat_add n
  rw [sum.tsum_eq] at split
  simp only [d, Finset.sum_sub_distrib, Complex.sum_inv_natCast_add_one] at split
  have eqn : digamma z - (Real.log X:ℂ) =
      (((harmonic n:ℚ):ℂ) - (Real.log X:ℂ)) -
        (∑ j ∈ Finset.range n, (z+(j:ℂ))⁻¹) +
        (∑' j : ℕ, d (j+n)) - Real.eulerMascheroniConstant := by
    dsimp only [d]
    linear_combination -split
  rw [eqn]
  calc
    _ ≤ (‖((harmonic n:ℚ):ℂ) - (Real.log X:ℂ)‖ + ‖∑ j ∈ Finset.range n, (z+(j:ℂ))⁻¹‖ +
        ‖∑' j : ℕ, d (j+n)‖) + ‖(Real.eulerMascheroniConstant:ℂ)‖ := by
      grw [norm_sub_le, norm_add_le, norm_sub_le]
    _ ≤ _ := by rw [Complex.norm_real, Real.norm_eq_abs]; linarith
set_option maxHeartbeats 900000 in
theorem H_logDeriv {s : ℂ} (hp : 0 < s.re) (h1 : s ≠ 1) :
    deriv H s / H s = 1/s + 1/(s-1) +
      (digamma (s/2) - log (Real.pi : ℂ))/2 := by
  have h0 : s ≠ 0 := by intro e; simp [e] at hp
  have hπ : (Real.pi:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hpow : (Real.pi:ℂ)^(-s/2) ≠ 0 := by simp [cpow_eq_zero_iff,hπ]
  have hreg (m : ℕ) : s/2 ≠ -(m:ℂ) := by
    intro he
    have := congrArg Complex.re he
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have d := ((hasDerivAt_id' s).neg.div_const 2).const_cpow (c := (Real.pi:ℂ)) (Or.inl hπ)
  change HasDerivAt (fun z : ℂ ↦ (Real.pi:ℂ)^(-z/2)) ((Real.pi:ℂ)^(-s/2)*log (Real.pi:ℂ)*(-1/2)) s at d
  have hG := (differentiableAt_Gamma _ hreg).comp s (((hasDerivAt_id' s).div_const 2).differentiableAt)
  have hga : logDeriv Gammaℝ s = (digamma (s/2) - log (Real.pi : ℂ))/2 := by
    change logDeriv (fun z : ℂ ↦ (Real.pi:ℂ)^(-z/2) * Gamma (z/2)) s = _
    rw [logDeriv_fun_mul (f := fun z : ℂ ↦ (Real.pi:ℂ)^(-z/2)) (g := fun z : ℂ ↦ Gamma (z/2)) s hpow
      (Gamma_ne_zero hreg) d.differentiableAt hG,
      ((hasDerivAt_id' s).div_const 2).logDeriv_Gamma hreg,logDeriv_apply,d.deriv]
    field_simp [hpow]
    ring
  have dg := d.differentiableAt.mul hG
  change logDeriv H s = _
  unfold H
  change logDeriv (fun z : ℂ ↦ z*(z-1)*Gammaℝ z * (2:ℂ)⁻¹) s = _
  rw [logDeriv_mul_const s _ (inv_ne_zero (by norm_num : (2:ℂ) ≠ 0)),
    logDeriv_fun_mul (f := fun z : ℂ ↦ z*(z-1)) s (mul_ne_zero h0 (sub_ne_zero.mpr h1))
      (Gammaℝ_ne_zero_of_re_pos hp) (by fun_prop) dg,
    logDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z-1) s h0 (sub_ne_zero.mpr h1) (by fun_prop) (by fun_prop), hga,
    logDeriv_id',logDeriv_apply,((hasDerivAt_id' s).sub_const 1).deriv]

theorem critical_arc {u v L : ℝ} (hu : 0 < u) (huv : u ≤ v) (hL : L ≠ 0)
    (hv : riemannZeta (line v) ≠ 0) :
    ∃ D : ℝ → ℝ, ∃ phase : ℝ → ℂ, ContinuousOn phase (Set.Icc u v) ∧
      (∀ t ∈ Set.Icc u v, (D t : ℂ)*exp (phase t) = H (line t)*G L (line t)) ∧
      |(phase v).im-(phase u).im| ≤ ((N₀ v - N₀ u : ℕ) + 1 : ℝ) * Real.pi := by
  let F := fun s : ℂ ↦ xi s / 2 + deriv xi s / (L:ℂ)
  have ident (t : ℝ) : F (line t) = H (line t)*G L (line t) := by
    have hp : 0 < (line t).re := by simp [line]
    dsimp [F,G]
    rw [← H_zeta hp (line_ne_one _)]
    field_simp [H_ne hp (line_ne_one t), Complex.ofReal_ne_zero.mpr hL]
  have smooth (s : ℂ) : AnalyticAt ℂ F s := by
    dsimp only [F, div_eq_mul_inv]
    exact ((xi_smooth.analyticAt s).mul analyticAt_const).add ((xi_smooth.analyticAt s).deriv.mul analyticAt_const)
  have reg (t : ℝ) : AnalyticAt ℝ (fun x ↦ F (line x)) t := by
    have m : AnalyticAt ℝ line t :=
      analyticAt_const.add ((Complex.ofRealCLM.analyticAt t).mul analyticAt_const)
    exact (smooth _).restrictScalars.comp m
  have hp : 0 < (line v).re := by simp [line]
  have hn : F (line v) ≠ 0 := by
    intro he
    have er := critical_phase v L hL
    rw [← ident, he] at er
    have hz : xi (line v) = 0 := Complex.ext (by simpa using er.symm) (by simp [xi_real])
    exact mul_ne_zero (H_ne hp (line_ne_one v)) hv ((H_zeta hp (line_ne_one v)).trans hz)
  obtain ⟨D,phase,hc,hh⟩ := real_arc_log huv reg hn
  have eqn t ht := (hh t ht).trans (ident t)
  exact ⟨D,phase,hc,eqn,line_phase_bound hu huv hL hv hc eqn⟩
/-- Uniform on a fixed strip, with X the scale of the block at both endpoints. -/
theorem H_block {b : ℝ} (hb : 1 ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ} {s : ℂ}, 2 ≤ X → 1/4 ≤ s.re → s.re ≤ b →
      X ≤ s.im → s.im ≤ 2*X → ‖deriv H s/H s - (Real.log X:ℂ)/2‖ ≤ C := by
  let K := 3 + |Real.eulerMascheroniConstant| + 2*((b+2)+1)/(1/8)
  refine ⟨2+K+‖log (Real.pi:ℂ)‖, by dsimp [K]; positivity, ?_⟩
  intro X s hX hr hr' hi hi'
  have hp : 0 < s.re := by linarith
  have h1 : s ≠ 1 := fun e ↦ by simp [e] at hi; linarith
  have small (z : ℂ) (hz : X ≤ z.im) : ‖1/z‖ ≤ 1 := by
    rw [one_div, norm_inv, inv_le_one₀ (by
      have := Complex.im_le_norm z; linarith)]
    linarith [Complex.im_le_norm z]
  have size : ‖s/2‖ ≤ (b+2)*X := by
    rw [norm_div, Complex.norm_ofNat]
    apply (div_le_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have h := Complex.norm_le_abs_re_add_abs_im s
    rw [abs_of_pos hp, abs_of_nonneg (by linarith : 0 ≤ s.im)] at h
    nlinarith [mul_nonneg (show 0 ≤ b by linarith) (show 0 ≤ X-1 by linarith)]
  have dg : ‖digamma (s/2)-(Real.log X:ℂ)‖ ≤ K :=
    digamma_block (a := 1/8) (by norm_num) (by norm_num) (by linarith) hX
      (by simp; linarith) (by rw [Complex.div_ofNat_im,abs_of_nonneg (by linarith : 0 ≤ s.im/2)]; linarith) size
  rw [H_logDeriv hp h1, show 1/s + 1/(s-1) + (digamma (s/2)-log (Real.pi:ℂ))/2 -
    (Real.log X:ℂ)/2 = (1/s + 1/(s-1)) + ((digamma (s/2)-(Real.log X:ℂ))-log (Real.pi:ℂ))/2 by ring]
  calc
    _ ≤ (‖1/s‖ + ‖1/(s-1)‖) + (‖digamma (s/2)-(Real.log X:ℂ)‖ + ‖log (Real.pi:ℂ)‖)/2 := by
      grw [norm_add_le, norm_add_le]
      apply add_le_add_right
      rw [norm_div, Complex.norm_ofNat]
      exact div_le_div_of_nonneg_right (norm_sub_le ..) (by norm_num)
    _ ≤ _ := by linarith [small s hi, small (s-1) (by simpa using hi), norm_nonneg (log (Real.pi:ℂ)),
      norm_nonneg (digamma (s/2)-(Real.log X:ℂ))]
/-- A purely imaginary perturbation of the completed auxiliary function preserves
every real-part crossing on the line and removes all its common zeros there. -/
def shifted (L e : ℝ) (s : ℂ) : ℂ := xi s/2 + deriv xi s/(L:ℂ) + e*I

theorem shifted_re (L e t : ℝ) : (shifted L e (line t)).re = (xi (line t)).re/2 := by
  simp [shifted,Complex.add_re,Complex.div_re,Complex.mul_re,deriv_xi_re,
    Complex.normSq_apply,Complex.div_ofNat_re]

theorem shifted_nonzero {u v L : ℝ} (hu : 0 < u) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ t ∈ Set.Icc u v, shifted L e (line t) ≠ 0 := by
  classical
  let S := zerosBelow (v+1)
  have sep : ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ z ∈ S, e ≠ -(shifted L 0 z).im := by
    apply S.finite_toSet.eventually_all.mpr
    intro z _
    by_cases h : 0 < -(shifted L 0 z).im
    · exact ((eventually_lt_nhds h).filter_mono nhdsWithin_le_nhds).mono fun _ h ↦ h.ne
    · filter_upwards [self_mem_nhdsWithin] with e he
      exact ne_of_gt ((le_of_not_gt h).trans_lt he)
  filter_upwards [sep] with e he
  intro t ht eq
  have hr := shifted_re L e t
  rw [eq,Complex.zero_re] at hr
  have hz : xi (line t) = 0 := Complex.ext (by simpa using hr.symm) (by simp [xi_real])
  have hp : 0 < (line t).re := by simp [line]
  have ζz := (mul_eq_zero.mp ((H_zeta hp (line_ne_one t)).trans hz)).resolve_left (H_ne hp (line_ne_one t))
  have hs : line t ∈ S := mem_zerosBelow.mpr ⟨ζz,hp,by rw [line_re]; norm_num,by simpa [line] using hu.trans_le ht.1,
    by simp [line]; linarith [ht.2]⟩
  apply he _ hs
  have hh : shifted L e (line t) = shifted L 0 (line t) + e*I := by simp [shifted]
  have im := congrArg Complex.im (hh.symm.trans eq)
  simp only [Complex.add_im,Complex.mul_I_im, Complex.ofReal_re,Complex.zero_im] at im
  linarith

/-- A contour-ready bound on the integral of the logarithmic derivative along the
critical edge. The constant is independent of the small imaginary perturbation. -/
theorem shifted_left_integral_of_nonzero {u v L e : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hv : riemannZeta (line v) ≠ 0) (he : ∀ t ∈ Set.Icc u v, shifted L e (line t) ≠ 0) :
    |(∫ t in u..v, I * logDeriv (shifted L e) (line t)).im| ≤
        ((N₀ v - N₀ u : ℕ)+1:ℝ)*Real.pi := by
  let f := shifted L e
  let q := fun t ↦ I * logDeriv f (line t)
  have hf (s : ℂ) : AnalyticAt ℂ f s := by
    dsimp only [f,shifted,div_eq_mul_inv]
    exact (((xi_smooth.analyticAt s).mul analyticAt_const).add
      ((xi_smooth.analyticAt s).deriv.mul analyticAt_const)).add analyticAt_const
  have line' (t : ℝ) : HasDerivAt line I t := by
    change HasDerivAt (fun t : ℝ ↦ (1/2:ℂ) + t*I) I t
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add (1/2:ℂ)
  have hc : ContinuousOn q (Set.Icc u v) := fun t ht ↦ (continuousAt_const.mul
    (((hf _).deriv.div (hf _) (he t ht)).continuousAt.comp (line' t).continuousAt)).continuousWithinAt
  have df (t : ℝ) (ht : t ∈ Set.Icc u v) : HasDerivAt (fun x ↦ f (line x)) (q t*f (line t)) t := by
    have comp := (hf (line t)).differentiableAt.hasDerivAt.scomp t (line' t)
    have hn : f (line t) ≠ 0 := he t ht
    change HasDerivAt (fun x : ℝ ↦ f (line x)) (I * deriv f (line t)) t at comp
    have eq : q t * f (line t) = I * deriv f (line t) := by
      dsimp only [q, logDeriv_apply]
      field_simp
    rw [eq]
    exact comp
  obtain ⟨phase,_,hphase⟩ := Ingham.edge_log_exists huv (Set.left_mem_Icc.mpr huv)
    (exp_log (he u (Set.left_mem_Icc.mpr huv))) df hc
  have H := line_phase_bound_of_real hu huv hv (D := fun _ ↦ 1)
    (show ContinuousOn phase _ from fun t ht ↦ (hphase t ht).1.continuousAt.continuousWithinAt)
    (fun t ht ↦ by rw [(hphase t ht).2,one_mul]; exact shifted_re L e t)
  have intg := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ (hphase t (Set.uIcc_of_le huv ▸ ht)).1) (hc.intervalIntegrable_of_Icc huv)
  change |(∫ t in u..v, q t).im| ≤ _
  rw [intg,Complex.sub_im]
  exact H
theorem shifted_left_integral {u v L : ℝ} (hu : 0 < u) (huv : u ≤ v)
    (hv : riemannZeta (line v) ≠ 0) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), |(∫ t in u..v, I * logDeriv (shifted L e) (line t)).im| ≤
      ((N₀ v - N₀ u : ℕ)+1:ℝ)*Real.pi :=
  (shifted_nonzero hu).mono fun _ h ↦ shifted_left_integral_of_nonzero hu huv hv h
/-- Signed main term on the left of the full zero-counting rectangle. -/
theorem zeta_left_main : ∃ C : ℝ, 0 < C ∧ ∀ {s : ℂ}, s.re = -(1/2) → 2 ≤ s.im →
    ‖logDeriv riemannZeta s + (Real.log s.im:ℂ)‖ ≤ C := by
  obtain ⟨B,hB,bnd⟩ := ShortPrimes.right_log_bound
  let A := ‖log (2*(Real.pi:ℂ))‖
  let K := 3 + |Real.eulerMascheroniConstant| + 2*((2:ℝ)+1)/1
  let P := (Real.pi:ℂ)/2
  refine ⟨A+K+‖P‖+B+1,by dsimp only [A,K]; positivity,?_⟩
  intro s hr hi
  let z := 1-s
  have re : z.re=3/2 := by simp [z,hr]; ring
  have im : z.im= -s.im := by simp [z]
  have ni (n : ℤ) : z ≠ n := fun he ↦ by
    have hh := congrArg Complex.im he
    rw [im,Complex.intCast_im] at hh
    linarith
  have funEq := logDeriv_riemannZeta_one_sub ni (riemannZeta_ne_zero_of_one_le_re (by rw [re];norm_num))
  rw [show 1-z=s by dsimp only [z]; ring] at funEq
  have dg : ‖digamma z - (Real.log s.im:ℂ)‖ ≤ K := by
    apply digamma_block (a := 1) (B := 2) (by norm_num) le_rfl (by norm_num) hi (by rw [re]; norm_num)
    · rw [im,abs_neg,abs_of_nonneg (by linarith)]; linarith
    · have hh := norm_le_abs_re_add_abs_im z
      rw [re,im,abs_neg,abs_of_nonneg (by linarith : 0 ≤ s.im)] at hh
      norm_num at hh
      linarith
  have tan_le {w : ℂ} (hw : w.re = 3*Real.pi/4) : ‖tan w‖ ≤ 1 := by
    have eq : w = ((Real.pi:ℂ)+(Real.pi:ℂ)/2)-conj w := by
      apply Complex.ext <;> simp [hw]; ring
    have sinid : sin w = -conj (cos w) := by
      conv_lhs => rw [eq,sin_sub,sin_add,cos_add]
      simp [Complex.cos_conj]
    rw [Complex.tan,norm_div,sinid,norm_neg,RCLike.norm_conj]
    by_cases zero : ‖cos w‖=0 <;> simp [zero]
  have tanb := tan_le (w := (Real.pi:ℂ)*z/2) (by
    rw [show (2:ℂ)=((2:ℝ):ℂ) by norm_num,Complex.div_ofReal_re,Complex.re_ofReal_mul,re]; ring)
  have eqn : logDeriv riemannZeta s + (Real.log s.im:ℂ) =
      log (2*(Real.pi:ℂ)) - (digamma z - (Real.log s.im:ℂ)) +
        P * tan ((Real.pi:ℂ)*z/2) - logDeriv riemannZeta z := by
    dsimp only [P]; linear_combination funEq
  rw [eqn]
  calc
    _ ≤ A + ‖digamma z - (Real.log s.im:ℂ)‖ + ‖P‖*‖tan ((Real.pi:ℂ)*z/2)‖
        + ‖logDeriv riemannZeta z‖ := by
      grw [norm_sub_le,norm_add_le,norm_sub_le,norm_mul]
    _ ≤ _ := by linarith [bnd z re,mul_le_mul_of_nonneg_left tanb (norm_nonneg P)]
set_option maxHeartbeats 850000 in
/-- Explicit main term before selecting horizontal cuts. The two residual
horizontal integrals have fixed width two. -/
theorem count_on_good_cuts : ∃ C : ℝ, 0 < C ∧ ∀ {u v Mu Mv : ℝ},
    2 ≤ u → u ≤ v → (∀ p : ℂ, riemannZeta p = 0 → p.im ≠ u ∧ p.im ≠ v) →
    (∀ s : ℂ, -(1/2) ≤ s.re → s.re ≤ 3/2 → s.im = u → ‖logDeriv riemannZeta s‖ ≤ Mu) →
    (∀ s : ℂ, -(1/2) ≤ s.re → s.re ≤ 3/2 → s.im = v → ‖logDeriv riemannZeta s‖ ≤ Mv) →
    |2*Real.pi*((N v:ℝ)-N u) - (v*Real.log v-u*Real.log u-v+u)| ≤
      C*(v-u)+2*(Mu+Mv) := by
  obtain ⟨A,hA,hleft⟩ := zeta_left_main
  obtain ⟨B,hB,hright⟩ := ShortPrimes.right_log_bound
  refine ⟨A+B,by linarith,?_⟩
  intro u v Mu Mv hu huv cut lower upper
  let a : ℝ := -(1/2)
  let b : ℝ := 3/2
  let Z := logDeriv riemannZeta
  have ih (t M : ℝ) (h : ∀ s : ℂ, a ≤ s.re → s.re ≤ b → s.im = t → ‖Z s‖ ≤ M) :
      |(HIntegral Z a b t).im| ≤ 2*M := by
    apply (abs_im_le_norm _).trans
    have eq : |b-a| = 2 := by norm_num [a,b]
    rw [mul_comm,← eq]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le (by norm_num [a,b] : a ≤ b)] at hx
    exact h _ (by simpa using hx.1.le) (by simpa using hx.2) (by simp)
  have right : |(VIntegral Z b u v).im| ≤ B*(v-u) := by
    change |(I * (∫ t in u..v, Z ((b:ℂ)+t*I))).im| ≤ _
    rw [I_mul_im]
    apply (abs_re_le_norm _).trans
    rw [← abs_of_nonneg (sub_nonneg.mpr huv)]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro t _
    exact hright _ (by simp [b])
  let f := fun t : ℝ ↦ Z ((a:ℂ)+t*I)
  have fi : IntervalIntegrable f MeasureTheory.volume u v := by
    apply ContinuousOn.intervalIntegrable_of_Icc huv
    intro t ht
    have hs : (a:ℂ)+t*I ≠ 1 := fun he ↦ by
      have := congrArg Complex.re he; norm_num [a] at this
    have hne : riemannZeta ((a:ℂ)+t*I) ≠ 0 := by
      intro hz
      have hi : ((a:ℂ)+t*I).im ≠ 0 := by simp; linarith [ht.1]
      have h := reflect_zero hz hi
      exact riemannZeta_ne_zero_of_one_le_re (by simp [a]) h
    have han := analyticOn_riemannZeta _ hs
    exact ((han.deriv.div han hne).continuousAt.comp (f := fun t : ℝ ↦ (a:ℂ)+t*I)
      (by fun_prop)).continuousWithinAt
  have ilog : IntervalIntegrable (fun t : ℝ ↦ (Real.log t:ℂ)) MeasureTheory.volume u v :=
    (Complex.continuous_ofReal.comp_continuousOn (Real.continuousOn_log.mono
      (fun t (ht : t ∈ Set.Icc u v) ↦ by simpa using (by linarith [ht.1] : t ≠ 0)))).intervalIntegrable_of_Icc huv
  have ie := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
    (f := fun t : ℝ ↦ f t + (Real.log t:ℂ)) (C := A) (fun t ht ↦
    by
      rw [Set.uIoc_of_le huv] at ht
      simpa only [f,Z,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,zero_add]
        using hleft (s := (a:ℂ)+t*I) (by simp [a]) (by simp; linarith [ht.1]))
  rw [intervalIntegral.integral_add fi ilog,intervalIntegral.integral_ofReal,
    integral_log,abs_of_nonneg (sub_nonneg.mpr huv)] at ie
  have left : |(VIntegral Z a u v).im+(v*Real.log v-u*Real.log u-v+u)| ≤ A*(v-u) := by
    change |(I*(∫ t in u..v,f t)).im + _| ≤ _
    rw [I_mul_im]
    simpa only [Complex.add_re,Complex.ofReal_re] using (abs_re_le_norm _).trans ie
  have eqn := full_count_integral (by linarith : 0<u) huv cut
  change (HIntegral Z a b u - HIntegral Z a b v + VIntegral Z b u v - VIntegral Z a u v).im = _ at eqn
  simp only [Complex.sub_im,Complex.add_im] at eqn
  obtain ⟨r₁,r₂⟩ := abs_le.mp right
  obtain ⟨l₁,l₂⟩ := abs_le.mp left
  obtain ⟨b₁,b₂⟩ := abs_le.mp (ih u Mu lower)
  obtain ⟨t₁,t₂⟩ := abs_le.mp (ih v Mv upper)
  rw [abs_le]
  constructor <;> linarith
private theorem nearby_log_product {x y : ℝ} (hx : 2 ≤ x) (h : x ≤ y) (hy : y ≤ x+2) :
    y*Real.log y - x*Real.log x ≤ 5*x := by
  have ly : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have l₁ : Real.log y ≤ y := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have l₂ := Real.log_le_log (by linarith : 0 < y) (by linarith : y ≤ 2*x)
  rw [Real.log_mul (by norm_num) (by linarith)] at l₂
  linarith [mul_le_mul_of_nonneg_right (by linarith : y-x ≤ 2) ly,
    mul_le_mul_of_nonneg_left l₂ (by linarith : 0 ≤ x),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (by linarith : 0 ≤ x)]

/-- Uniform leading term, including real endpoints that are zero ordinates. -/
theorem count_main_error : ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in atTop,
    |2*Real.pi*(N T:ℝ) - T*Real.log T| ≤ C*T := by
  obtain ⟨A,hA,rectangle⟩ := count_on_good_cuts
  obtain ⟨B,hB,cut⟩ := near_good_cut
  obtain ⟨Y,hY⟩ := eventually_atTop.mp cut
  let X := max Y 2
  have X₂ : 2 ≤ X := le_max_right ..
  have hX : 0 < X := by linarith
  obtain ⟨u,hu₁,hu₂,clearU,edgeU⟩ := hY X (le_max_left ..)
  let K := 2*Real.pi*(N u:ℝ)-u*Real.log u+u
  let D := |K|+A+2*(B*X)+2*B+1
  have hD : 0 < D := by dsimp only [D]; positivity
  have good {T : ℝ} (hT : u ≤ T) : ∃ v : ℝ, T ≤ v ∧ v ≤ T+2 ∧
      |2*Real.pi*(N v:ℝ)-v*Real.log v| ≤ D*v := by
    obtain ⟨v,hv₁,hv₂,clearV,edgeV⟩ := hY T ((le_max_left Y 2).trans (hu₁.trans hT))
    have H := rectangle (X₂.trans hu₁) (hT.trans hv₁) (fun z hz ↦ ⟨clearU z hz,clearV z hz⟩) edgeU edgeV
    have hν : 1 ≤ v := by linarith
    rw [abs_le] at H
    refine ⟨v,hv₁,hv₂,?_⟩
    rw [abs_le]
    have k₁ := mul_le_mul_of_nonneg_left hν (abs_nonneg K)
    have k₂ := mul_le_mul_of_nonneg_left hν (by positivity : 0 ≤ 2*(B*X))
    have k₃ := mul_le_mul_of_nonneg_left hv₁ hB.le
    dsimp only [D]
    have eK : K = 2*Real.pi*(N u:ℝ)-u*Real.log u+u := rfl
    constructor <;> linarith [H.1,H.2,le_abs_self K,neg_abs_le K,eK,
      mul_nonneg hA.le (by linarith : 0 ≤ u)]
  refine ⟨2*D+5,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (u+2)] with T ht
  obtain ⟨p,hp₁,hp₂,hp⟩ := good (T := T-2) (by linarith)
  obtain ⟨q,hq₁,hq₂,hq⟩ := good (T := T) (by linarith)
  have pT : p ≤ T := by linarith
  have hi := nearby_log_product (x := T) (by linarith) hq₁ hq₂
  have lo := nearby_log_product (x := p) (by linarith) pT (by linarith)
  have pN : (N p:ℝ) ≤ N T := by exact_mod_cast N_mono pT
  have qN : (N T:ℝ) ≤ N q := by exact_mod_cast N_mono hq₁
  have a := mul_le_mul_of_nonneg_left pN (by positivity : 0 ≤ 2*Real.pi)
  have b := mul_le_mul_of_nonneg_left qN (by positivity : 0 ≤ 2*Real.pi)
  rw [abs_le] at hp hq ⊢
  constructor <;> linarith [hp.1,hq.2,mul_le_mul_of_nonneg_left pT hD.le,
    mul_le_mul_of_nonneg_left (by linarith : q ≤ 2*T) hD.le,mul_nonneg hD.le (by linarith : 0 ≤ T)]
private theorem normalized_count {f : ℝ → ℝ} {C : ℝ}
    (h : ∀ᶠ T : ℝ in atTop, |2*Real.pi*f T-T*Real.log T| ≤ C*T) :
    Tendsto (fun T ↦ 2*Real.pi*f T/(T*Real.log T)) atTop (𝓝 1) := by
  have err : Tendsto (fun T ↦ 2*Real.pi*f T/(T*Real.log T)-1) atTop (𝓝 0) := by
    apply squeeze_zero_norm' _ ((tendsto_const_nhds (x := C)).div_atTop Real.tendsto_log_atTop)
    filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T he ht
    have hp : 0 < T := by linarith
    have hL : 0 < Real.log T := Real.log_pos ht
    change |2*Real.pi*f T/(T*Real.log T)-1| ≤ C/Real.log T
    rw [div_sub_one (mul_pos hp hL).ne',abs_div,abs_of_pos (mul_pos hp hL)]
    calc
      _ ≤ (C*T)/(T*Real.log T) := div_le_div_of_nonneg_right he (by positivity)
      _ = _ := by field_simp
  simpa only [sub_add_cancel,zero_add] using err.add_const 1

theorem N_asymptotic :
    Tendsto (fun T : ℝ ↦ 2*Real.pi*(N T:ℝ)/(T*Real.log T)) atTop (𝓝 1) := by
  obtain ⟨_,_,h⟩ := count_main_error
  exact normalized_count h

theorem N_block_asymptotic :
    Tendsto (fun X : ℝ ↦ 2*Real.pi*((N (2*X):ℝ)-N X)/(X*Real.log X)) atTop (𝓝 1) := by
  obtain ⟨C,hC,h⟩ := count_main_error
  apply normalized_count (C := 3*C+2*Real.log 2)
  have twice : Tendsto (fun X : ℝ ↦ 2*X) atTop atTop := tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [h,twice.eventually h,eventually_gt_atTop (1:ℝ)] with X one two hX
  rw [Real.log_mul (by norm_num) (by linarith : X ≠ 0)] at two
  rw [abs_le] at one two ⊢
  constructor <;> linarith [one.1,one.2,two.1,two.2,mul_nonneg (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    (by linarith : 0 ≤ X)]

theorem N_atTop : Tendsto (fun T : ℝ ↦ (N T:ℝ)) atTop atTop := by
  obtain ⟨C,_,h⟩ := count_main_error
  apply tendsto_atTop_mono' _ _ tendsto_id
  filter_upwards [h, Real.tendsto_log_atTop.eventually_ge_atTop (C+2*Real.pi),
    eventually_gt_atTop (0:ℝ)] with T H hl ht
  have e := (abs_le.mp H).1
  have hh := mul_le_mul_of_nonneg_left hl ht.le
  change T ≤ (N T:ℝ)
  apply (le_of_mul_le_mul_left (a := 2*Real.pi) _ (by positivity))
  linarith
/-- The perturbed auxiliary divided by the same archimedean factor. -/
def shiftedG (L e : ℝ) (s : ℂ) := shifted L e s / H s

private theorem H_regular {s : ℂ} (hr : 0 < s.re) : AnalyticAt ℂ H s := by
  have hγ : AnalyticAt ℂ Gammaℝ s := by
    have z := differentiable_Gammaℝ_inv.analyticAt s
    simpa only [Pi.inv_def,inv_inv] using z.inv (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hr))
  exact (((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hγ).div analyticAt_const (by norm_num : (2:ℂ)≠0))

private theorem shifted_analytic (L e : ℝ) (s : ℂ) : AnalyticAt ℂ (shifted L e) s := by
  unfold shifted
  simp only [div_eq_mul_inv]
  exact (((xi_smooth.analyticAt s).mul analyticAt_const).add
    ((xi_smooth.analyticAt s).deriv.mul analyticAt_const)).add analyticAt_const

set_option maxHeartbeats 900000 in
/-- Positive half-strip argument principle, including the gamma main term and
the genuine critical-line zero count. The three outer edges are displayed. -/
theorem auxiliary_rectangle : ∃ C : ℝ, 0 < C ∧ ∀ {X u v b : ℝ},
    2 ≤ X → X ≤ u → u ≤ v → v ≤ 2*X → 1/2 ≤ b → riemannZeta (line v) ≠ 0 →
    ∀ e : ℝ, (∀ t ∈ Set.Icc u v, shifted (Real.log X) e (line t) ≠ 0) →
      let g := shiftedG (Real.log X) e
      let z : ℂ := ⟨1/2,u⟩
      let w : ℂ := ⟨b,v⟩
      (∀ p ∈ RectangleBorder z w, g p ≠ 0) →
      (v-u)*((Real.log X)/2) ≤ ((N₀ v - N₀ u : ℕ)+1:ℝ)*Real.pi + C*(v-u) +
        2*Real.pi*(∑ p ∈ (divisor_support_rectangle_finite g z w).toFinset,
          ((MeromorphicOn.divisor g (Rectangle z w) p : ℤ):ℝ)) +
        |(HIntegral (logDeriv g) (1/2) b u - HIntegral (logDeriv g) (1/2) b v +
          VIntegral (logDeriv g) b u v).im| := by
  obtain ⟨C,hC,Hbound⟩ := H_block (b := 1) le_rfl
  refine ⟨C,hC,?_⟩
  intro X u v b hX hu huv hv hb hz
  let L := Real.log X
  intro e he'
  have he := shifted_left_integral_of_nonzero (by linarith : 0<u) huv hz he'
  let g := shiftedG L e
  let z : ℂ := ⟨1/2,u⟩
  let w : ℂ := ⟨b,v⟩
  let K := Rectangle z w
  change (∀ p ∈ RectangleBorder z w, g p ≠ 0) → _
  intro border
  have pos {p : ℂ} (hp : p ∈ K) : 0 < p.re ∧ p ≠ 1 := by
    have re := (Set.uIcc_of_le hb ▸ hp.1 : p.re ∈ Set.Icc (1/2) b)
    have im := (Set.uIcc_of_le huv ▸ hp.2 : p.im ∈ Set.Icc u v)
    exact ⟨by linarith [re.1],fun ee ↦ by rw [ee,one_im] at im; linarith [im.1]⟩
  have ha : AnalyticOnNhd ℂ g K := fun p hp ↦ (shifted_analytic _ _ p).div
    (H_regular (pos hp).1) (H_ne (pos hp).1 (pos hp).2)
  have corner : z ∈ RectangleBorder z w := Or.inl (Or.inl (Or.inl ⟨Set.left_mem_uIcc,rfl⟩))
  have hzK := rectangleBorder_subset_rectangle z w corner
  have connected : IsPreconnected K := by
    change IsPreconnected (Rectangle z w)
    rw [Rectangle,segment_reProdIm_segment_eq_convexHull]
    exact (convex_convexHull ..).isPreconnected
  have fin {p : ℂ} (hp : p ∈ K) : meromorphicOrderAt g p ≠ ⊤ := by
    have h := ha.analyticOrderAt_ne_top_of_isPreconnected connected hzK hp (by
      rw [(ha z hzK).analyticOrderAt_eq_zero.mpr (border z corner)]; simp)
    rw [(ha p hp).meromorphicOrderAt_eq,← Nat.cast_analyticOrderNatAt h]; simp
  have noBd : Disjoint (RectangleBorder z w) (MeromorphicOn.divisor g K).support := by
    apply Set.disjoint_left.mpr
    intro p hp hd
    have hK := rectangleBorder_subset_rectangle z w hp
    apply hd
    rw [MeromorphicOn.AnalyticOnNhd.divisor_apply ha hK,(ha p hK).analyticOrderAt_eq_zero.mpr (border p hp)]
    simp
  have rect := rectangleIntegral_logDeriv_eq_sum_meromorphicOrderAt (z := z) (w := w) (f := g)
    hb huv ha.meromorphicOn (fun p hp ↦ (ha p hp).meromorphicAt.deriv.div (ha p hp).meromorphicAt)
    (fun _ hp ↦ fin hp) noBd
  let D := ∑ p ∈ (divisor_support_rectangle_finite g z w).toFinset,
      ((MeromorphicOn.divisor g K p : ℤ):ℝ)
  change (1/(2*Real.pi*I):ℂ)*RectangleIntegral (logDeriv g) z w = _ at rect
  rw [one_div,inv_mul_eq_iff_eq_mul₀ (by simp [Real.pi_ne_zero])] at rect
  have cast : (D:ℂ) = ∑ p ∈ (divisor_support_rectangle_finite g z w).toFinset,
      ((MeromorphicOn.divisor g K p : ℤ):ℂ) := by dsimp only [D]; push_cast; rfl
  rw [← cast] at rect
  let O := HIntegral (logDeriv g) (1/2) b u - HIntegral (logDeriv g) (1/2) b v + VIntegral (logDeriv g) b u v
  have winding := congrArg Complex.im rect
  change (O - VIntegral (logDeriv g) (1/2) u v).im = _ at winding
  simp only [Complex.sub_im,Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,
    Complex.I_im,Complex.re_ofNat,Complex.im_ofNat,mul_zero,mul_one,zero_mul,sub_zero,zero_add,add_zero] at winding
  have Hpos (t : ℝ) : 0 < (line t).re := by simp [line]
  let f := shifted L e
  let A := fun t ↦ I * logDeriv f (line t)
  let B := fun t ↦ I * logDeriv H (line t)
  have lin (t : ℝ) : ContinuousAt line t := by unfold line; fun_prop
  have intA : IntervalIntegrable A MeasureTheory.volume u v :=
    (show ContinuousOn A (Set.Icc u v) from fun t ht ↦ (continuousAt_const.mul
      (((shifted_analytic L e _).deriv.div (shifted_analytic L e _) (he' t ht)).continuousAt.comp (lin t))).continuousWithinAt).intervalIntegrable_of_Icc huv
  have intB : IntervalIntegrable B MeasureTheory.volume u v :=
    (show ContinuousOn B (Set.Icc u v) from fun t _ ↦ (continuousAt_const.mul
      (((H_regular (Hpos t)).deriv.div (H_regular (Hpos t)) (H_ne (Hpos t) (line_ne_one t))).continuousAt.comp
      (lin t))).continuousWithinAt).intervalIntegrable_of_Icc huv
  have edge : VIntegral (logDeriv g) (1/2) u v = (∫ t in u..v, A t) - ∫ t in u..v, B t := by
    rw [← intervalIntegral.integral_sub intA intB]
    simp only [VIntegral,smul_eq_mul,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_ofNat]
    change I*(∫ t in u..v,logDeriv g (line t)) = _
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le huv] at ht
    dsimp only [A,B,g,f]
    unfold shiftedG
    rw [logDeriv_fun_div (line t) (he' t ht) (H_ne (Hpos t) (line_ne_one t))
      (shifted_analytic _ _ _).differentiableAt (H_regular (Hpos t)).differentiableAt,mul_sub]
  have gamma := intervalIntegral.norm_integral_le_of_norm_le_const (a := u) (b := v)
    (f := fun t ↦ B t - I*((L:ℂ)/2)) (C := C) (fun t ht ↦ by
      rw [Set.uIoc_of_le huv] at ht
      dsimp only [B,logDeriv_apply]
      rw [← mul_sub,norm_mul,norm_I,one_mul]
      exact Hbound (s := line t) hX (by rw [line_re]; norm_num) (by rw [line_re]; norm_num)
        (by simp [line]; linarith [ht.1]) (by simp [line]; linarith [ht.2]))
  rw [intervalIntegral.integral_sub intB intervalIntegrable_const,intervalIntegral.integral_const,
    abs_of_nonneg (sub_nonneg.mpr huv)] at gamma
  have ang := (abs_im_le_norm _).trans gamma
  simp only [Complex.sub_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.div_ofNat_re,Complex.div_ofNat_im,zero_mul,one_mul,
    zero_add,add_zero] at ang
  rw [edge,Complex.sub_im] at winding
  change |(∫ t in u..v,A t).im| ≤ _ at he
  change (v-u)*(L/2) ≤ _ + _ + 2*Real.pi*D + |O.im|
  linarith [(abs_le.mp ang).1,(abs_le.mp he).2,neg_abs_le O.im]
theorem shiftedG_eq {s : ℂ} (hr : 0 < s.re) (h1 : s ≠ 1) (L e : ℝ) :
    shiftedG L e s = G L s + (e:ℂ)*I/H s := by
  rw [shiftedG,shifted,G,← H_zeta hr h1,add_div,add_div,mul_div_assoc]
  by_cases hL : L=0
  · simp [hL,H_ne hr h1]
  · field_simp [H_ne hr h1,Complex.ofReal_ne_zero.mpr hL]

theorem shiftedG_analytic {s : ℂ} (hr : 0 < s.re) (h1 : s ≠ 1) (L e : ℝ) :
    AnalyticAt ℂ (shiftedG L e) s :=
  (shifted_analytic L e s).div (H_regular hr) (H_ne hr h1)

/-- The perturbation may depend on the fixed block. After multiplication by
any continuous weight it tends to zero uniformly on the specified compact. -/
theorem perturb_on_compact {K : Set ℂ} (hK : IsCompact K) (reg : ∀ s ∈ K, 0 < s.re ∧ s ≠ 1)
    {ψ : ℂ → ℂ} (hψ : ContinuousOn ψ K) (L : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ s ∈ K, ‖shiftedG L e s*ψ s - G L s*ψ s‖ ≤ η := by
  let f := fun s ↦ (I/H s)*ψ s
  have hc : ContinuousOn f K := fun s hs ↦ ((continuousAt_const.div (H_regular (reg s hs).1).continuousAt
    (H_ne (reg s hs).1 (reg s hs).2)).continuousWithinAt.mul (hψ s hs))
  obtain ⟨A,bd⟩ := hK.bddAbove_image hc.norm
  have pos : 0 < |A|+1 := by positivity
  filter_upwards [(eventually_lt_nhds (div_pos hη pos)).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with e hE he s hs
  change 0 < e at he
  have id : shiftedG L e s*ψ s-G L s*ψ s = (e:ℂ)*f s := by
    rw [shiftedG_eq (reg s hs).1 (reg s hs).2]; dsimp only [f]; ring
  rw [id,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos he]
  have hh : ‖f s‖ ≤ A := bd (Set.mem_image_of_mem _ hs)
  have eη := (lt_div_iff₀ pos).mp hE
  linarith [mul_le_mul_of_nonneg_left (hh.trans (le_abs_self A)) he.le]
theorem right_ratio_control : ∃ m : ℝ, 0 < m ∧ ∀ᶠ X : ℝ in atTop, ∀ s : ℂ, s.re = 3/2 →
    X ≤ s.im → s.im ≤ 2*X → m ≤ ‖riemannZeta s‖ ∧
    ‖G (Real.log X) s / riemannZeta s - 1‖ ≤ 1/4 := by
  obtain ⟨A,hA,ab⟩ := H_block (b := 3/2) (by norm_num)
  obtain ⟨B,hB,bb⟩ := ShortPrimes.right_log_bound
  obtain ⟨J,hJ,jb⟩ := ShortPrimes.inverse_series_lower (3/2) (by norm_num)
  refine ⟨1/J,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (2:ℝ),Real.tendsto_log_atTop.eventually_ge_atTop (4*(A+B))] with X hX hi
  intro s hr h₁ h₂
  refine ⟨(div_le_iff₀ hJ).mpr (by linarith [jb s hr]),?_⟩
  let L := Real.log X
  have hp : 0 < s.re := by linarith
  have hn := riemannZeta_ne_zero_of_one_le_re (s := s) (by linarith)
  have hL : 0 < L := Real.log_pos (by linarith)
  have eqn := sub_eq_iff_eq_add.mp (G_sub_V hp (fun e ↦ by norm_num [e] at hr) hL.ne')
  have eq : G L s/riemannZeta s - 1 = ((deriv H s/H s - (L:ℂ)/2)+logDeriv riemannZeta s)/(L:ℂ) := by
    rw [eqn,V,logDeriv_apply]; field_simp [hn,Complex.ofReal_ne_zero.mpr hL.ne']; ring
  change ‖G L s/riemannZeta s - 1‖ ≤ _
  rw [eq,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hL,div_le_iff₀ hL]
  apply (norm_add_le ..).trans
  linarith [ab hX (by linarith : 1/4 ≤ s.re) hr.le h₁ h₂,bb s hr]
theorem shiftedG_line_ne {L e t : ℝ} (hn : shifted L e (line t) ≠ 0) : shiftedG L e (line t) ≠ 0 :=
  div_ne_zero hn (H_ne (by simp [line]) (line_ne_one t))
theorem H_regular_at {s : ℂ} (hr : 0 < s.re) : AnalyticAt ℂ H s := H_regular hr
theorem H_nonzero_at {s : ℂ} (hr : 0 < s.re) (h1 : s ≠ 1) : H s ≠ 0 := H_ne hr h1
end Levinson

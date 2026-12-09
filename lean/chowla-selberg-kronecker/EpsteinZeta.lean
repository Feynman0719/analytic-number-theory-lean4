import Mathlib.NumberTheory.ModularForms.EisensteinSeries.Summable
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

section
open Filter Real
open scoped Topology UpperHalfPlane
namespace KroneckerLimit

/-- Area-normalized summand. At the origin the negative real power is zero for s > 1. -/
noncomputable def term (τ : ℍ) (s : ℝ) (v : ℤ × ℤ) : ℝ :=
  τ.im ^ s * ‖(v.1 : ℂ) * τ + v.2‖ ^ (-(2*s))

noncomputable def epsteinZeta (τ : ℍ) (s : ℝ) : ℝ := ∑' v, term τ s v

theorem term_origin (τ : ℍ) {s : ℝ} (hs : 1 < s) : term τ s (0,0) = 0 := by
  simp [term, Real.zero_rpow (show -(2*s) ≠ 0 by linarith)]

theorem summable_epstein (τ : ℍ) {s : ℝ} (hs : 1 < s) : Summable (term τ s) := by
  have H := EisensteinSeries.summable_one_div_norm_rpow (k := 2*s) (by linarith)
  have K : Summable (fun x : Fin 2 → ℤ ↦ ‖(x 0 : ℂ)*τ + x 1‖ ^ (-(2*s))) := (H.mul_left (EisensteinSeries.r τ ^ (-(2*s)))).of_nonneg_of_le
    (fun _ ↦ by positivity) (EisensteinSeries.summand_bound τ (by linarith : 0 ≤ 2*s))
  exact (finTwoArrowEquiv ℤ).summable_iff.mp (K.mul_left (τ.im ^ s))

theorem epstein_rows (τ : ℍ) {s : ℝ} (hs : 1 < s) :
    epsteinZeta τ s = ∑' m : ℤ, ∑' n : ℤ, term τ s (m,n) :=
  (summable_epstein τ hs).tsum_prod

theorem zero_row (τ : ℍ) {s : ℝ} (hs : 1 < s) :
    ∑' n : ℤ, term τ s (0,n) = τ.im^s * (2 * (riemannZeta ((2*s : ℝ) : ℂ)).re) := by
  have h := HurwitzZeta.hasSum_int_hurwitzZetaEven 0 (s := ((2*s : ℝ) : ℂ))
    (by simpa using (show 1 < 2*s by linarith))
  simp only [add_zero, AddCircle.coe_zero, HurwitzZeta.hurwitzZetaEven_zero] at h
  apply HasSum.tsum_eq
  refine (((Complex.hasSum_re h).mul_left 2).mul_left (τ.im ^ s)).congr_fun fun n ↦ ?_
  simp only [term, Int.cast_zero, zero_mul, zero_add, Complex.norm_intCast,
    Real.rpow_neg (abs_nonneg _), ← Complex.ofReal_cpow (abs_nonneg _),
    ← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_ofNat, Complex.ofReal_re]
  ring

/-- Coefficient of the zeta factor contributed by the integrated nonzero rows. -/
noncomputable def massFactor (y s : ℝ) : ℝ :=
  (2 * √π) * (Gamma (s-1/2) / Gamma s) * y ^ (1-s)

private theorem massFactor_one (y : ℝ) : massFactor y 1 = 2*π := by
  norm_num [massFactor, Gamma_one_half_eq, show (1:ℝ)-1/2=1/2 by norm_num]
  nlinarith [Real.sq_sqrt Real.pi_pos.le]

set_option maxHeartbeats 1500000 in
private theorem massFactor_deriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (massFactor y) (-2*π*(2*log 2 + log y)) 1 := by
  have hg : HasDerivAt Gamma (-√π * (eulerMascheroniConstant + 2 * log 2)) (1-1/2) := by
    rw [show (1:ℝ)-1/2=1/2 by norm_num]
    exact Real.hasDerivAt_Gamma_one_half
  have ht : HasDerivAt (fun t : ℝ ↦ t-1/2) 1 1 := (hasDerivAt_id 1).sub_const _
  have ha := hg.comp 1 ht
  have hb : HasDerivAt (fun t : ℝ ↦ 1-t) (0-1) 1 := (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))
  have hc := ((ha.div Real.hasDerivAt_Gamma_one (by simp)).const_mul (2*√π)).mul
    (hb.const_rpow hy)
  refine hc.congr_deriv ?_
  norm_num [Function.comp_def, Gamma_one_half_eq, show (1:ℝ)-1/2=1/2 by norm_num]
  ring_nf
  simp [Real.sq_sqrt Real.pi_pos.le]
  ring

theorem mass_limit {y : ℝ} (hy : 0 < y) :
    Tendsto (fun s : ℝ ↦ massFactor y s * (riemannZeta ((2*s-1 : ℝ) : ℂ)).re - π/(s-1))
      (𝓝[>] 1) (𝓝 (2*π*eulerMascheroniConstant - π*(2*log 2 + log y))) := by
  have ht : Tendsto (fun s : ℝ ↦ 2*s-1) (𝓝[>] 1) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht' : Continuous (fun s : ℝ ↦ 2*s-1) := by fun_prop
      convert (ht'.continuousAt (x := 1)).continuousWithinAt.tendsto using 1; norm_num
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact show 1 < 2*s-1 by linarith [Set.mem_Ioi.mp hs]
  have hz := Complex.continuous_re.continuousAt.tendsto.comp
    (ZetaAsymptotics.tendsto_riemannZeta_sub_one_div_nhds_right.comp ht)
  have hd := (massFactor_deriv hy).tendsto_slope.mono_left (nhdsGT_le_nhdsNE 1)
  have hc := (massFactor_deriv hy).continuousAt.continuousWithinAt
    (s := Set.Ioi 1) |>.tendsto
  have H := (hc.mul hz).add (hd.div_const 2)
  rw [massFactor_one] at H
  convert H.congr' _ using 1
  · simp; ring
  · filter_upwards [self_mem_nhdsWithin] with s hs
    simp only [Function.comp_apply, slope_def_field, massFactor_one]
    have hh : 1 < s := hs
    have hden : 2*s-1-1 ≠ 0 := by linarith
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div, Complex.sub_re, Complex.ofReal_re]
    field_simp [hden, sub_ne_zero.mpr hh.ne']; ring

theorem log_eta (τ : ℍ) : log ‖ModularForm.eta τ‖ =
    -π * τ.im / 12 + ∑' n, log ‖1 - ModularForm.eta_q n τ‖ := by
  have hm := ModularForm.summable_eta_q τ
  have hl : Summable (fun n ↦ log ‖1 - ModularForm.eta_q n τ‖) := by
    simpa only [sub_eq_add_neg] using hm.summable_log_norm_one_add
  have hp : Multipliable (fun n ↦ 1 - ModularForm.eta_q n τ) := by
    simpa only [sub_eq_add_neg] using multipliable_one_add_of_summable hm
  rw [ModularForm.eta, norm_mul, log_mul (norm_ne_zero_iff.mpr (Function.Periodic.qParam_ne_zero _))
    (norm_ne_zero_iff.mpr (ModularForm.eta_tprod_ne_zero τ.im_pos)),
    Function.Periodic.norm_qParam, log_exp, hp.norm_tprod,
    ← Real.rexp_tsum_eq_tprod (fun n ↦ norm_pos_iff.mpr (ModularForm.one_sub_eta_q_ne_zero n τ.im_pos)) hl,
    log_exp]
  change -2*π*τ.im/24 + _ = _
  ring

end KroneckerLimit
end

section
open Filter Real
open scoped Topology UpperHalfPlane
namespace KroneckerLimit

theorem zero_row_limit (τ : ℍ) :
    Tendsto (fun s : ℝ ↦ ∑' n : ℤ, term τ s (0,n)) (𝓝[>] 1) (𝓝 (τ.im * π^2 / 3)) := by
  have hz := (differentiableAt_riemannZeta (s := 2) (by norm_num)).continuousAt
  have harg : ContinuousAt (fun s : ℝ ↦ ((2*s : ℝ) : ℂ)) 1 := by fun_prop
  have hz' : ContinuousAt (fun s : ℝ ↦ (riemannZeta ((2*s : ℝ) : ℂ)).re) 1 := by
    have hcomp := ContinuousAt.comp (g := riemannZeta) (f := fun s : ℝ ↦ ((2*s : ℝ) : ℂ)) (x := 1) (by simpa using hz) harg
    exact Complex.continuous_re.continuousAt.comp hcomp
  have H : ContinuousAt (fun s : ℝ ↦ τ.im^s * (2*(riemannZeta ((2*s : ℝ) : ℂ)).re)) 1 :=
    ((continuousAt_const.rpow continuousAt_id (Or.inl τ.im_pos.ne'))).mul
      (continuousAt_const.mul hz')
  convert H.continuousWithinAt.tendsto.congr' (f₂ := fun s ↦ ∑' n : ℤ, term τ s (0,n)) _ using 1
  · norm_num [riemannZeta_two, ← Complex.ofReal_pow, ← Complex.ofReal_div]; ring
  · filter_upwards [self_mem_nhdsWithin] with s hs using (zero_row τ hs).symm

/-- The imaginary part of the paired cotangent expansion gives the translated Poisson kernel. -/
theorem poisson_row (z : ℍ) :
    ∑' n : ℤ, z.im / ‖(z : ℂ) + n‖^2 = -(((π : ℂ) * Complex.cot (π * z)).im) := by
  let f (n : ℤ) := z.im / ‖(z : ℂ) + n‖^2
  have hf : Summable f := by
    have := (EisensteinSeries.linear_right_summable z 1 (k := 2) (by decide)).norm.mul_left z.im
    simpa [f, div_eq_mul_inv, norm_inv, norm_pow] using this
  have hi (n : ℤ) : (1 / ((z : ℂ) + n)).im = -f n := by
    simp [Complex.inv_im, f, Complex.sq_norm, div_eq_mul_inv]
  have hd := congrArg Complex.im (cot_series_rep' z.coe_mem_integerComplement)
  rw [Complex.sub_im, Complex.im_tsum (summable_cotTerm z.coe_mem_integerComplement)] at hd
  have he (n : ℕ) :
      (1 / ((z:ℂ) - (n+1)) + 1 / (z+(n+1))).im =
        -(f (-(↑n+1)) + f (↑n+1)) := by
    rw [Complex.add_im]
    have hneg := hi (-(↑n+1))
    have hpos := hi (↑n+1)
    push_cast at hneg hpos
    simpa [sub_eq_add_neg, add_comm] using congrArg₂ (· + ·) hneg hpos
  simp_rw [he] at hd
  rw [tsum_neg] at hd
  have iz := hi 0
  simp only [Int.cast_zero, add_zero] at iz
  change ∑' n, f n = _
  rw [← tsum_nat_add_neg_add_one hf]
  have hpos := (summable_int_iff_summable_nat_and_neg.mp hf).1
  have hneg := (summable_int_iff_summable_nat_and_neg.mp hf).2
  have hshift := (summable_nat_add_iff 1).mpr hneg
  simp only [Nat.cast_add, Nat.cast_one] at hshift
  have hps := (summable_nat_add_iff 1).mpr hpos
  simp only [Nat.cast_add, Nat.cast_one] at hps
  rw [hpos.tsum_add hshift, ← hpos.sum_add_tsum_nat_add 1]
  rw [Summable.tsum_add hshift hps] at hd
  simp only [Finset.sum_range_one, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at *
  linarith

end KroneckerLimit
end

section
open Real ComplexConjugate
open scoped UpperHalfPlane
namespace KroneckerLimit

noncomputable def latticeArea (ω₁ ω₂ : ℂ) : ℝ := |(conj ω₁ * ω₂).im|

noncomputable def latticeEpsteinZeta (ω₁ ω₂ : ℂ) (s : ℝ) : ℝ :=
  ∑' v : ℤ × ℤ, latticeArea ω₁ ω₂ ^ s * ‖(v.1:ℂ)*ω₂ + (v.2:ℂ)*ω₁‖^(-(2*s))

theorem lattice_normalization (ω₁ ω₂ : ℂ) (hind : (conj ω₁ * ω₂).im ≠ 0) :
    ∃ τ : ℍ, τ.im = |(ω₂/ω₁).im| ∧ ∀ s : ℝ,
      latticeEpsteinZeta ω₁ ω₂ s = epsteinZeta τ s := by
  have hw : ω₁ ≠ 0 := by rintro rfl; simp at hind
  let z := ω₂ / ω₁
  have he : (conj ω₁ * ω₂).im = ‖ω₁‖^2*z.im := by
    have h : conj ω₁ * ω₂ = ((‖ω₁‖^2 : ℝ):ℂ)*z := by
      rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self]
      dsimp [z]; field_simp
    rw [h, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hz : z.im ≠ 0 := by intro h; simp [he,h] at hind
  have hchoice : ∃ τ : ℍ, τ.im = |z.im| ∧
      ∀ (m n : ℤ), ‖(m:ℂ)*τ+n‖ = ‖(m:ℂ)*z+n‖ := by
    rcases lt_or_gt_of_ne hz with hn | hp
    · refine ⟨⟨conj z, by simpa using hn⟩, ?_, ?_⟩
      · exact (abs_of_neg hn).symm
      · intro m n
        simpa using Complex.norm_conj ((m:ℂ)*z+n)
    · exact ⟨⟨z,hp⟩, (abs_of_pos hp).symm, fun _ _ ↦ rfl⟩
  obtain ⟨τ,hτ,hnorm⟩ := hchoice
  refine ⟨τ,hτ, fun s ↦ tsum_congr fun v ↦ ?_⟩
  have hn : ‖(v.1:ℂ)*ω₂ + (v.2:ℂ)*ω₁‖ = ‖ω₁‖ * ‖(v.1:ℂ)*z+v.2‖ := by
    rw [← norm_mul]; congr 1; dsimp [z]; field_simp
  change latticeArea ω₁ ω₂ ^ s * _ = term τ s v
  rw [latticeArea, he, abs_mul, abs_of_nonneg (sq_nonneg _), term, hτ, hnorm, hn,
    Real.mul_rpow (sq_nonneg _) (abs_nonneg _) , Real.mul_rpow (norm_nonneg _) (norm_nonneg _),
    ← Real.rpow_natCast_mul (norm_nonneg _)]
  have hcancel : ‖ω₁‖ ^ ((2:ℝ)*s) * ‖ω₁‖ ^ (-(2*s)) = 1 := by
    rw [← Real.rpow_add (norm_pos_iff.mpr hw), add_neg_cancel, Real.rpow_zero]
  push_cast
  linear_combination |z.im|^s * ‖(v.1:ℂ)*z+v.2‖^(-(2*s)) * hcancel

end KroneckerLimit
end

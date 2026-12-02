import XiLine
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.Liouville

noncomputable section
open Complex Filter Set Metric Asymptotics Bornology Polynomial
open scoped Topology
namespace Newman

private theorem entire_log {f : ℂ → ℂ} (hf : Differentiable ℂ f) (hn : ∀ z, f z≠0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z, Complex.exp (g z)=f z := by
  have hd := hf.deriv.div hf hn
  obtain ⟨g,h0,hg⟩ := hd.isExactOn_univ.with_val_at 0 (Complex.log (f 0))
  have gd (z : ℂ) := hg z (mem_univ _)
  let F (z : ℂ) := f z * Complex.exp (-g z)
  have dF (z : ℂ) : HasDerivAt F 0 z := by
    convert (hf z).hasDerivAt.mul (gd z).neg.cexp using 1
    dsimp
    field_simp [hn z]
    ring
  refine ⟨g,fun z => (gd z).differentiableAt,fun z => ?_⟩
  have h := is_const_of_deriv_eq_zero (fun x => (dF x).differentiableAt) (fun x => (dF x).deriv) z 0
  change F z=F 0 at h
  have h' : f z / Complex.exp (g z) = 1 := by
    simpa [F,h0,Complex.exp_neg,Complex.exp_log (hn 0),← div_eq_mul_inv,hn 0] using h
  exact ((div_eq_one_iff_eq (Complex.exp_ne_zero _)).mp h').symm

theorem zero_of_gaussian_growth {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {A : ℝ} (hA : 0 < A) (hbound : ∀ z, ‖f z‖ ≤ Real.exp (A*(1+‖z‖^2)))
    (hlim : Tendsto (fun x : ℝ => ‖f x‖) atTop (𝓝 1)) (h0 : ‖f 0‖ ≠ 1) :
    ∃ z, f z = 0 := by
  by_contra! hn
  obtain ⟨g,hg,he⟩ := entire_log hf hn
  have hr (z : ℂ) : (g z).re ≤ A*(1+‖z‖^2) := by
    apply Real.exp_le_exp.mp
    rw [← Complex.norm_exp,he]
    exact hbound z
  have hO : g =O[cobounded ℂ] (fun z => z^2) := by
    apply Asymptotics.IsBigO.of_bound (10*A + 3*‖g 0‖)
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1:ℝ)] with z hz
    let r := ‖z‖
    have hr1 : 1≤r := hz
    have hr0 : 0<r := by linarith
    have bc := Complex.borelCaratheodory (f := g) (R := 2*r) (M := A*(1+(2*r)^2))
      (by positivity) hg.differentiableOn (fun x hx => (hr x).trans (by
        gcongr
        exact (mem_ball_zero_iff.mp hx).le)) (by positivity)
      (z := z) (mem_ball_zero_iff.mpr (show r<2*r by linarith))
    change ‖g z‖ ≤ _ at bc
    change ‖g z‖ ≤ 2*(A*(1+(2*r)^2))*r/(2*r-r)+‖g 0‖*(2*r+r)/(2*r-r) at bc
    rw [show 2*r-r=r by ring,show 2*r+r=3*r by ring] at bc
    have bc' : ‖g z‖ ≤ 2*(A*(1+(2*r)^2))+3*‖g 0‖ := by
      convert bc using 1
      field_simp
    rw [norm_pow]
    change _ ≤ _*r^2
    have hs : 1≤r^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hs hA.le,mul_le_mul_of_nonneg_left hs (norm_nonneg (g 0))]
  obtain ⟨p,hdeg,hp⟩ := hg.exists_eq_polynomial_eval_of_isBigO_pow hO
  let q : ℝ[X] := ∑ j ∈ Finset.range (p.natDegree+1), C (p.coeff j).re * Polynomial.X^j
  have hq (x : ℝ) : q.eval x = (g x).re := by
    rw [hp]; change q.eval x = (p.eval (x:ℂ)).re
    rw [Polynomial.eval_eq_sum_range (p := p)]
    simp [q,Polynomial.eval_finsetSum,Complex.re_sum,Complex.mul_re,← Complex.ofReal_pow]
  have ht : Tendsto (fun x : ℝ => q.eval x) atTop (𝓝 0) := by
    have h := (Real.continuousAt_log one_ne_zero).tendsto.comp hlim
    simpa only [Function.comp_def,← he,Complex.norm_exp,Real.log_exp,Real.log_one,← hq] using h
  have hc : q.natDegree=0 := by
    by_contra! hd
    have hp' : 0<q.degree := Polynomial.natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)
    have hinf := q.tendsto_norm_atTop hp' (show Tendsto (fun x : ℝ => ‖x‖) atTop atTop from
      tendsto_atTop_mono (f := id) (fun x => le_abs_self x) tendsto_id)
    obtain ⟨x,h1,h2⟩ := ((hinf.eventually_gt_atTop 1).and
      (ht.norm.eventually_lt_const (show ‖(0:ℝ)‖<1 by norm_num))).exists
    linarith
  have hconst (x : ℝ) : q.eval x = q.coeff 0 := by
    conv_lhs => rw [Polynomial.eq_C_of_natDegree_eq_zero hc,Polynomial.eval_C]
  have hl : q.coeff 0 = 0 := tendsto_nhds_unique tendsto_const_nhds (by simpa only [hconst] using ht)
  apply h0
  rw [← he,Complex.norm_exp,← Complex.ofReal_zero,← hq,hconst,hl,Real.exp_zero]

end Newman

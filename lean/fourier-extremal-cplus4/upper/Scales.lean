import FormulaErrors
open Real
noncomputable section
namespace SplineGap
def scaleU (x : ℝ) := log (1+c*log x/sqrt x)/2
def scaleY (x : ℝ) := scaleU x * sqrt (x*exp (scaleU x))
def scaleB (x : ℝ) := x * exp ((1-radius)*scaleU x)

theorem largeLog {x : ℝ} (hx : X ≤ x) : 42 ≤ log x := by
  have he := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 42
  rw [←Real.exp_nat_mul] at he
  norm_num at he
  apply (Real.le_log_iff_exp_le (show 0 < x by exact lt_of_lt_of_le (by norm_num [X]) hx)).2
  apply le_trans _ hx
  unfold X
  linarith only [he]

private theorem smallRatios {L : ℝ} (hL : 42 ≤ L) :
    L ≤ 0.00000004*exp (L/2) ∧ L^2 ≤ 0.000002*exp (L/2) := by
  let e := exp ((L-42)/4)
  have he : 1 ≤ e := Real.one_le_exp (by linarith)
  have h : L ≤ 42*e := by dsimp [e]; linarith [Real.add_one_le_exp ((L-42)/4)]
  have he21 : (1300000000:ℝ) ≤ exp 21 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2.71828)
      (show (2.71828:ℝ) ≤ exp 1 by linarith [Real.exp_one_gt_d9]) 21
    rw [←Real.exp_nat_mul] at hh
    norm_num at hh
    linarith
  have hid : exp (L/2) = exp 21 * e^2 := by
    dsimp [e]; rw [←exp_nat_mul,←exp_add]; congr 1; ring
  rw [hid]
  have hbig := mul_le_mul_of_nonneg_right he21 (sq_nonneg e)
  have hpow := pow_le_pow_left₀ (by linarith : 0≤L) h 2
  have he2 : e ≤ e^2 := by nlinarith [mul_nonneg (show 0≤e by linarith) (show 0≤e-1 by linarith)]
  constructor <;> nlinarith only [h,hbig,hpow,he2,sq_nonneg e]

theorem scaleEstimates {x : ℝ} (hx : X ≤ x) :
    0 < scaleU x ∧ scaleU x ≤ 0.00000002 ∧ 0 ≤ scaleY x ∧
    scaleY x * scaleU x ≤ 0.000001 ∧ c*log x/2-0.000001 ≤ scaleY x ∧
    log (1/scaleU x) ≤ log x/2-log (c*log x/2)+0.000001 ∧ 2 ≤ scaleB x := by
  let L := log x
  let s := sqrt x
  let η := c*L/s
  let u := scaleU x
  let Y := scaleY x
  have hx' : 0<x := lt_of_lt_of_le (by norm_num [X]) hx
  have hs : 0<s := Real.sqrt_pos.2 hx'
  have hL : 42 ≤ L := largeLog hx
  have hL' : 0<L := by linarith
  have hLf : exp (L/2) = s := by dsimp [L,s]; rw [exp_half,exp_log hx']
  obtain ⟨hrat,hsq⟩ := smallRatios hL
  rw [hLf] at hrat hsq
  have hc : 0<c := by norm_num [c]
  have hc' : c≤1 := by norm_num [c]
  have heta : 0<η := div_pos (mul_pos hc hL') hs
  have hηs : η*s=c*L := div_mul_cancel₀ _ hs.ne'
  have hcL : c*L ≤ L := by simpa using mul_le_mul_of_nonneg_right hc' hL'.le
  have hη : η ≤ 0.00000004 := (div_le_iff₀ hs).2 (hcL.trans hrat)
  have hlog : 2*u=log (1+η) := by dsimp [u,scaleU,η,L,s]; ring
  have hu : 0<u := by have := Real.log_pos (show 1<1+η by linarith); linarith
  have hU : u≤η/2 := by linarith [Real.log_le_sub_one_of_pos (show 0<1+η by linarith)]
  have hU' : u≤0.00000002 := by linarith
  have he := Real.le_log_one_add_of_nonneg heta.le
  have hlow : η/(η+2) ≤ u := by
    rw [div_le_iff₀ (by linarith)] at he ⊢
    rw [←hlog] at he
    linarith
  have hroot : 1 ≤ sqrt (exp u) := by
    exact (Real.le_sqrt (by norm_num) (exp_pos _).le).2 (by simpa using Real.one_le_exp hu.le)
  have hroot' : sqrt (exp u) ≤ 2 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, (Real.exp_le_exp.mpr (by linarith : u≤1)).trans (by linarith [Real.exp_one_lt_d9])⟩
  have hYeq : Y=u*s*sqrt (exp u) := by dsimp [Y,scaleY,u,s]; rw [Real.sqrt_mul hx'.le]; ring
  have hYlo : u*s ≤ Y := by rw [hYeq]; simpa using mul_le_mul_of_nonneg_left hroot (mul_nonneg hu.le hs.le)
  have hYhi : Y ≤ L := by
    rw [hYeq]; have := mul_le_mul_of_nonneg_left hroot' (mul_nonneg hu.le hs.le)
    have haux := mul_le_mul_of_nonneg_right hU hs.le
    nlinarith only [this,haux,hηs,hcL]
  have hYu : Y*u ≤ 0.000001 := by
    apply (mul_le_mul_of_nonneg_right hYhi hu.le).trans
    apply (mul_le_mul_of_nonneg_left hU hL'.le).trans
    apply le_of_mul_le_mul_right (a := s) _ hs
    have aux := mul_le_mul_of_nonneg_left hcL hL'.le
    nlinarith only [hsq,aux,congrArg (L*·) hηs]
  have hYfloor : c*L/2-0.000001 ≤ Y := by
    have hh := (div_le_iff₀ (by linarith)).mp hlow
    have a := mul_le_mul_of_nonneg_right hh hs.le
    have b := mul_le_mul_of_nonneg_right hU (show 0 ≤ η*s by positivity)
    have d : η*(η*s) ≤ 0.000002 := by
      apply le_of_mul_le_mul_right (a := s) _ hs
      have hsq' := mul_self_le_mul_self (mul_nonneg hc.le hL'.le) hcL
      nlinarith only [hsq,hsq',congrArg (fun y : ℝ => y*y) hηs]
    nlinarith only [a,b,d,hηs,hYlo]
  have hlogcap : log (1/u) ≤ L/2-log (c*L/2)+0.000001 := by
    have hid : (η+2)/η = (s/(c*L/2))*(1+η/2) := by
      field_simp
      nlinarith only [hηs,congrArg (η*·) hηs]
    have hh : 1/u ≤ (η+2)/η := by
      apply (div_le_div_iff₀ hu heta).2
      have h := (div_le_iff₀ (by linarith)).mp hlow
      linarith only [h]
    have hlog' := Real.log_le_log (by positivity) hh
    have hslog : log s = L/2 := by rw [←hLf,Real.log_exp]
    rw [hid,log_mul (by positivity) (by positivity),log_div hs.ne' (by positivity),hslog] at hlog'
    linarith [Real.log_le_sub_one_of_pos (show 0<1+η/2 by positivity)]
  have hb : 2 ≤ scaleB x := by
    have he := Real.add_one_le_exp ((1-radius)*u)
    have he' : 1/2 ≤ exp ((1-radius)*u) := by unfold radius at he ⊢; linarith
    have xx : 4≤x := (by norm_num [X] : (4:ℝ)≤X).trans hx
    exact (by norm_num : (2:ℝ)≤4*(1/2)).trans (mul_le_mul xx he' (by norm_num) hx'.le)
  exact ⟨hu,hU', (mul_nonneg hu.le hs.le).trans hYlo,hYu,hYfloor,hlogcap,hb⟩
end SplineGap

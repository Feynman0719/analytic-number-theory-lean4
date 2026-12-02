import FourthMoment
noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory Filter Ingham
open scoped ENNReal
namespace Fourth
private theorem finiteLp {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a≤b) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict (Ioc a b)) := by
  obtain ⟨c,_,hc⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hf.norm.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable ‖f c‖
  filter_upwards [ae_restrict_mem (μ:=volume) measurableSet_Ioc] with t ht
  exact hc ⟨ht.1.le,ht.2⟩

private theorem mixed_holder (f g : ℝ → ℂ) (hf : Continuous f) (hg : Continuous g) {a b : ℝ} (hab : a≤b) :
    (∫ t in a..b, ‖f t*g t‖^(4/3:ℝ)) ≤
    (∫ t in a..b, ‖f t‖^4)^(1/3:ℝ)*(∫ t in a..b, ‖g t‖^2)^(2/3:ℝ) := by
  let p := (4/3:ℝ)
  let U := fun t => ‖f t‖^p
  let V := fun t => ‖g t‖^p
  have cu : Continuous U := hf.norm.rpow_const fun _ => Or.inr (by norm_num [p])
  have cv : Continuous V := hg.norm.rpow_const fun _ => Or.inr (by norm_num [p])
  have HH := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=volume.restrict (Ioc a b))
    (f:=U) (g:=V) (p:=3) (q:=3/2) (by norm_num [Real.holderConjugate_iff])
    (Eventually.of_forall fun t => show 0≤U t by dsimp [U];positivity)
    (Eventually.of_forall fun t => show 0≤V t by dsimp [V];positivity)
    (finiteLp cu hab _) (finiteLp cv hab _)
  have ep (t : ℝ) : U t^(3:ℝ) = ‖f t‖^4 := by
    rw [show U t = ‖f t‖^p from rfl, ← Real.rpow_mul (norm_nonneg _)]
    norm_num [p]
  have eq (t : ℝ) : V t^(3/2:ℝ) = ‖g t‖^2 := by
    rw [show V t = ‖g t‖^p from rfl,← Real.rpow_mul (norm_nonneg _)]
    norm_num [p]
  simp only [intervalIntegral.integral_of_le hab,norm_mul,Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
  simpa only [ep,eq,show 1/(3/2:ℝ)=2/3 by norm_num,U,V,p] using HH

private theorem minus_one (z : ℂ) : ‖z-1‖^(4/3:ℝ) ≤ 4*(‖z‖^(4/3:ℝ)+1) := by
  have h2 : (2:ℝ)^(4/3:ℝ) ≤ 4 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) (by norm_num : (4/3:ℝ)≤2)).trans_eq
    norm_num
  have hz := norm_sub_le z 1
  rw [norm_one] at hz
  by_cases h : ‖z‖≤1
  · apply (Real.rpow_le_rpow (norm_nonneg _) (show ‖z-1‖≤2 by linarith) (by norm_num : (0:ℝ)≤4/3)).trans
    linarith [Real.rpow_nonneg (norm_nonneg z) (4/3:ℝ)]
  · apply (Real.rpow_le_rpow (norm_nonneg _) (show ‖z-1‖≤2*‖z‖ by linarith) (by norm_num : (0:ℝ)≤4/3)).trans
    rw [Real.mul_rpow (by norm_num) (norm_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg (norm_nonneg z) (4/3:ℝ))]

/-- Left endpoint of the subsequent interpolation, using the stage-③ mollifier itself. -/
theorem mollified_endpoint : ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ (X : ℕ), 2≤X+1 →
    ∀ T e : ℝ, 2≤T → 0≤e → e≤1 →
    (∫ t in e..T+e, ‖remainderK X ((1/2:ℝ)+t*I)‖^(4/3:ℝ)) ≤
    4*((A*T*(Real.log T)^4)^(1/3:ℝ)*(B*(T+(X+1))*Real.log (X+1))^(2/3:ℝ)+T) := by
  obtain ⟨A,hA,zeta⟩ := shifted_fourth_moment
  obtain ⟨B,_,hB,_,means⟩ := rectangle_means 1 (by norm_num)
  refine ⟨A,B,hA,hB,?_⟩
  intro X hx T e hT he he'
  let f := fun t : ℝ => riemannZeta (line (1/2) t)
  let g := fun t : ℝ => mollifier X (line (1/2) t)
  have cf : Continuous f := zcont
  have cg : Continuous g := by
    refine (continuous_iff_continuousAt.mpr fun s => (mollifier_analytic X s).continuousAt).comp ?_
    simp only [funext (line_eq (1/2))];fun_prop
  have ord : e≤T+e := by linarith
  have Z := zeta T e hT he he'
  have M := (means X hx T e (by linarith)).1
  simp_rw [← line_eq] at Z M ⊢
  have hold := mixed_holder f g cf cg ord
  have combined : (∫ t in e..T+e, ‖f t*g t‖^(4/3:ℝ)) ≤
      (A*T*(Real.log T)^4)^(1/3:ℝ)*(B*(T+(X+1))*Real.log (X+1))^(2/3:ℝ) := by
    apply hold.trans
    have zp := intervalIntegral.integral_nonneg_of_forall (μ:=volume) ord (fun t => show 0≤‖f t‖^4 by positivity)
    have gp := intervalIntegral.integral_nonneg_of_forall (μ:=volume) ord (fun t => show 0≤‖g t‖^2 by positivity)
    exact mul_le_mul (Real.rpow_le_rpow zp Z (by norm_num)) (Real.rpow_le_rpow gp M (by norm_num))
      (Real.rpow_nonneg gp _) (Real.rpow_nonneg (zp.trans Z) _)
  have cprod := (cf.mul cg).norm.rpow_const (p := (4/3:ℝ)) (fun _ => Or.inr (by norm_num))
  change Continuous (fun t => ‖f t*g t‖^(4/3:ℝ)) at cprod
  have crem := ((cf.mul cg).sub (continuous_const (y := (1:ℂ)))).norm.rpow_const (p := (4/3:ℝ)) (fun _ => Or.inr (by norm_num))
  apply (intervalIntegral.integral_mono_on ord (crem.intervalIntegrable _ _)
    ((continuous_const.mul (cprod.add continuous_const)).intervalIntegrable _ _) (fun t _ => minus_one (f t*g t))).trans
  change (∫ t in e..T+e, 4*(‖f t*g t‖^(4/3:ℝ)+1)) ≤ _
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (g:=fun _ : ℝ => (1:ℝ)) (cprod.intervalIntegrable _ _) intervalIntegrable_const]
  simp only [intervalIntegral.integral_const,add_sub_cancel_right,smul_eq_mul,mul_one]
  linarith

#print axioms finiteLp
#print axioms mixed_holder
#print axioms minus_one
end Fourth

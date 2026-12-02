import Mathlib.Analysis.MellinInversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic
noncomputable section
open Complex Real Set Filter MeasureTheory Asymptotics
open scoped Topology
namespace Levinson.Young

private def logCut : ℕ → ℝ → ℂ
  | 0 => (Ioc 0 1).indicator (fun _ ↦ 1)
  | n+1 => fun x ↦ Real.log x • logCut n x

private theorem logCut_eq (n : ℕ) (x : ℝ) :
    logCut n x = if x ∈ Ioc 0 1 then (Real.log x:ℂ)^n else 0 := by
  induction n with
  | zero => simp [logCut,Set.indicator]
  | succ n ih =>
    dsimp only [logCut]
    rw [ih]
    split <;> simp [pow_succ,Complex.real_smul,mul_comm]

private theorem cut_growth (n : ℕ) :
    LocallyIntegrableOn (logCut n) (Ioi 0) ∧
    (∀ a : ℝ, logCut n =O[atTop] (fun t : ℝ ↦ t^(-a))) ∧
    (∀ b : ℝ, 0<b → logCut n =O[𝓝[>] 0] (fun t : ℝ ↦ t^(-b))) := by
  induction n with
  | zero =>
    refine ⟨((locallyIntegrable_const (1:ℂ)).indicator measurableSet_Ioc).locallyIntegrableOn _,?_,?_⟩
    · intro a
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [eventually_gt_atTop (1:ℝ)] with x hx
      simp [logCut_eq,not_le.mpr hx]
    · intro b hb
      apply Asymptotics.IsBigO.of_bound 1
      filter_upwards [(eventually_lt_nhds (zero_lt_one : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds,
        self_mem_nhdsWithin] with x hx hp
      change 0 < x at hp
      simp [logCut_eq,hp,hx.le,abs_of_pos (Real.rpow_pos_of_pos hp (-b))]
      exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hp hx.le (by linarith)
  | succ n ih =>
    refine ⟨ih.1.continuousOn_smul isOpen_Ioi.isLocallyClosed (fun _ h ↦ (Real.continuousAt_log (ne_of_gt h)).continuousWithinAt),fun a ↦ isBigO_rpow_top_log_smul (lt_add_one a) (ih.2.1 _),
        fun b hb ↦ isBigO_rpow_zero_log_smul (show b/2<b by linarith) (ih.2.2 _ (by linarith))⟩

private theorem logCut_transform (n : ℕ) {s : ℂ} (hs : 0<s.re) :
    HasMellin (logCut n) s (((-1:ℂ)^n*n.factorial)/s^(n+1)) := by
  induction n generalizing s with
  | zero => simpa [logCut] using hasMellin_one_Ioc hs
  | succ n ih =>
    obtain ⟨reg,top,bot⟩ := cut_growth n
    obtain ⟨conv,hD⟩ := mellin_hasDerivAt_of_isBigO_rpow reg (top _) (lt_add_one s.re)
      (bot (s.re/2) (by linarith)) (show s.re/2<s.re by linarith)
    have hn : s ≠ 0 := fun e ↦ by simp [e] at hs
    have ds := (hasDerivAt_const s ((-1:ℂ)^n*n.factorial)).div
      ((hasDerivAt_id' s).pow (n+1)) (pow_ne_zero _ hn)
    have eq : mellin (logCut n) =ᶠ[𝓝 s] (fun w : ℂ ↦ ((-1:ℂ)^n*n.factorial)/w^(n+1)) :=
      (Complex.continuous_re.continuousAt.eventually_const_lt hs).mono (fun w hw ↦ (ih hw).2)
    refine ⟨conv,((hD.congr_of_eventuallyEq eq.symm).unique ds).trans ?_⟩
    simp only [Pi.pow_apply,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel,pow_succ,
      mul_one,zero_mul,zero_sub]
    field_simp

theorem invPower_integrable (n : ℕ) {d : ℝ} (hd : 0<d) :
    VerticalIntegrable (fun s : ℂ ↦ 1/s^(n+2)) d := by
  let z := fun t : ℝ ↦ (d:ℂ)+t*I
  have ne (t : ℝ) : z t ≠ 0 := fun e ↦ by have h := congrArg Complex.re e; simp [z] at h; linarith
  have sz (t : ℝ) : d ≤ ‖z t‖ := by simpa [z] using Complex.re_le_norm (z t)
  have base := (integrable_inv_one_add_mul_sq (inv_ne_zero hd.ne')).const_mul (1/d^(n+2))
  apply base.mono' ((continuous_const.div ((by dsimp [z]; fun_prop : Continuous z).pow _) (fun t ↦ pow_ne_zero _ (ne t))).aestronglyMeasurable)
  filter_upwards with t
  have sq : ‖z t‖^2=d^2+t^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; simp [z]; ring
  have np : 0 < ‖z t‖ := norm_pos_iff.mpr (ne t)
  change ‖(1:ℂ)/z t^(n+2)‖ ≤ _
  rw [norm_div,norm_one,norm_pow]
  change 1/‖z t‖^(n+2) ≤ (1/d^(n+2))*(1+(d⁻¹*t)^2)⁻¹
  rw [pow_add, sq, pow_add]
  field_simp
  exact pow_le_pow_left₀ hd.le (sz t) n

/-- Logarithmic Perron inversion. The argument is 1/y, giving the factor y^s
in the integral. Every order n+1 is positive, including at the cutoff y=1. -/
theorem log_perron (n : ℕ) {d y : ℝ} (hd : 0<d) (hy : 0<y) :
    mellinInv d (fun s : ℂ ↦ ((n+1).factorial:ℂ)/s^(n+2)) y⁻¹ =
      if 1 ≤ y then (Real.log y:ℂ)^(n+1) else 0 := by
  let k := n+1
  let c : ℂ := (-1)^k
  let f := fun x ↦ c*logCut k x
  have inv := invPower_integrable n hd
  have he (z : ℂ) (hz : 0<z.re) : mellin f z = ((n+1).factorial:ℂ)/z^(n+2) := by
    have h := (logCut_transform k hz).2
    dsimp only [mellin,f] at *
    simp_rw [smul_eq_mul,← mul_left_comm c,integral_const_mul] 
    simp only [smul_eq_mul] at h
    rw [h]
    change c * ((c * (k.factorial:ℂ))/_) = _
    have hc : c*c=1 := by dsimp [c]; rw [← mul_pow]; simp
    rw [← mul_div_assoc,← mul_assoc,hc,one_mul]
  have vi : VerticalIntegrable (mellin f) d := by
    apply (inv.const_mul ((n+1).factorial:ℂ)).congr
    filter_upwards with t
    rw [he ((d:ℂ)+t*I) (by simpa using hd)]
    ring
  have conv : MellinConvergent f (d:ℂ) := by
    have h := (logCut_transform k (s := d) (by simpa using hd)).1
    unfold MellinConvergent at *
    apply (h.const_mul c).congr
    filter_upwards with x
    simp [f,smul_eq_mul,mul_left_comm]
  have eqf {x : ℝ} (hx : 0<x) : f x = (max (-Real.log x) 0:ℝ)^k := by
    rw [show f x = c*logCut k x from rfl,logCut_eq]
    by_cases h : x≤1
    · rw [ite_eq_left (show x ∈ Ioc 0 1 from ⟨hx,h⟩),max_eq_left (by linarith [Real.log_nonpos hx.le h] : 0 ≤ -Real.log x)]
      push_cast
      dsimp [c]; rw [← mul_pow]; simp
    · rw [ite_eq_right (show x ∉ Ioc 0 1 from fun H ↦ h H.2),max_eq_right (by linarith [Real.log_pos (lt_of_not_ge h)] : -Real.log x ≤ 0)]
      simp [k]
  have cf : ContinuousAt f y⁻¹ := by
    have ht : ContinuousAt (fun x : ℝ ↦ ((max (-Real.log x) 0:ℝ)^k:ℂ)) y⁻¹ := by
      have := Real.continuousAt_log (inv_ne_zero hy.ne')
      fun_prop (disch := positivity)
    exact ht.congr ((eventually_gt_nhds (inv_pos.mpr hy)).mono fun x hx ↦ (eqf hx).symm)
  have mel := mellinInv_mellin_eq d f (inv_pos.mpr hy) conv vi cf
  convert mel using 1
  · unfold mellinInv
    congr 1
    apply integral_congr_ae
    filter_upwards with t
    rw [he _ (by simpa using hd)]
  · rw [eqf (inv_pos.mpr hy),Real.log_inv,neg_neg]
    split_ifs with h
    · rw [max_eq_left (Real.log_nonneg h)]

    · rw [max_eq_right (Real.log_nonpos hy.le (le_of_not_ge h))]; simp [k]
end Levinson.Young

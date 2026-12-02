import Gaussian

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
open Complex Set MeasureTheory Salt.SW
namespace MR2016

def curve (b u x t : ℝ) := kernel b u (point x t)*density (point x t)
private def g (v u t : ℝ) := Real.exp (-v * (t+u)^2)
private lemma g_int {v : ℝ} (hv : 0<v) (u : ℝ) : Integrable (g v u) :=
  (integrable_exp_neg_mul_sq hv).comp_add_right u
private lemma g_all (v u : ℝ) : (∫ t, g v u t) = Real.sqrt (Real.pi/v) := by
  unfold g
  rw [integral_add_right_eq_self (fun x : ℝ => Real.exp (-v*x^2)) u, integral_gaussian]

private lemma bound_set {S : Set ℝ} (hS : MeasurableSet S) {F : ℝ → ℂ}
    {v u c : ℝ} (hv : 0<v) (hc : 0≤c)
    (h : ∀ t ∈ S, ‖F t‖ ≤ c*g v u t) :
    ‖∫ t in S, F t‖ ≤ c*Real.sqrt (Real.pi/v) := by
  have hi := (g_int hv u).const_mul c
  calc
    _ ≤ ∫ t in S, c*g v u t := MeasureTheory.norm_integral_le_of_norm_le hi.integrableOn
      ((ae_restrict_iff' hS).mpr (ae_of_all _ h))
    _ ≤ ∫ t, c*g v u t := setIntegral_le_integral hi (ae_of_all _ fun t =>
      mul_nonneg hc (Real.exp_pos _).le)
    _ = _ := by rw [integral_const_mul,g_all]

private lemma right_int (b u : ℝ) : Integrable (curve b u 2) := by
  have hI (n : ℕ) : Continuous (term · n) := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [term,continuous_const]
    · simp only [term,LSeries.term_of_ne_zero hn,Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),point_eq]
      exact continuous_const.div (by fun_prop) (fun _ => Complex.exp_ne_zero _)
  have hM : AEStronglyMeasurable (fun t => density (point 2 t)) volume := by
    simp_rw [← density_series]
    exact (Measurable.tsum fun n => (hI n).measurable).aestronglyMeasurable
  have hK : Continuous (fun t => kernel b u (point 2 t)) := by simp only [kernel,point_eq]; fun_prop
  apply ((g_int zero_lt_one u).const_mul (Real.exp (2^2+b*2)*mass)).mono'
    (hK.aestronglyMeasurable.mul hM)
  filter_upwards [] with t
  change ‖kernel b u (point 2 t)*density (point 2 t)‖ ≤ _
  rw [norm_mul,kernel_norm]
  have e := mul_le_mul_of_nonneg_left (density_two t)
    (mul_nonneg (Real.exp_pos (2^2+b*2)).le (Real.exp_pos (-(t+u)^2)).le)
  simpa [g,mul_assoc,mul_comm,mul_left_comm] using e

private lemma tail {b U u : ℝ} (hU : 1≤U) (hu : |u|≤U/2) :
    ‖∫ t in (Ioc (-U) U)ᶜ, curve b u 2 t‖ ≤
      (Real.exp (4+b*2-U^2/8)*mass)*Real.sqrt (Real.pi/(1/2)) := by
  have hm : 0 ≤ mass := tsum_nonneg (fun _ => norm_nonneg _)
  apply bound_set (u := u) measurableSet_Ioc.compl (by norm_num) (mul_nonneg (Real.exp_pos _).le hm)
  intro t ht
  have ht' : U/2 ≤ |t+u| := by
    simp only [mem_compl_iff,mem_Ioc,not_and_or,not_lt,not_le] at ht
    rcases abs_le.mp hu with ⟨hlo,hhi⟩
    rcases ht with h | h
    · exact le_trans (by linarith : U/2 ≤ -(t+u)) (neg_le_abs _)
    · exact le_trans (by linarith : U/2 ≤ t+u) (le_abs_self _)
  have hsq := sq_le_sq' (by linarith [abs_nonneg (t+u)] : -|t+u| ≤ U/2) ht'
  rw [sq_abs] at hsq
  rw [curve,norm_mul,kernel_norm]
  calc
    _ ≤ (Real.exp (2^2+b*2)*Real.exp (-(t+u)^2))*mass :=
      mul_le_mul_of_nonneg_left (density_two t) (by positivity)
    _ ≤ _ := by
      unfold g
      rw [mul_right_comm _ mass, ← Real.exp_add, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) hm

/-- Uniform twisted Gaussian von Mangoldt estimate. The last two terms are the
horizontal edges and the omitted tails of the absolutely convergent line. -/
theorem smooth_vk : ∃ a C : ℝ, 0<a ∧ a≤1/8 ∧ 0<C ∧
    ∀ (U b u : ℝ), 1≤U → 0≤b → |u|≤U/2 →
    let d := a/vkDen U
    let M := d⁻¹ + stripBound C U
    ‖gaussConst*smoothSum b u - 2*(Real.pi:ℂ)*kernel b u 1‖ ≤
      (Real.exp ((1-d)^2+b*(1-d))*M)*Real.sqrt Real.pi +
      2*(Real.exp (4+b*2-U^2/4)*M)*(1+d) +
      (Real.exp (4+b*2-U^2/8)*mass)*Real.sqrt (Real.pi/(1/2)) := by
  obtain ⟨a,C,ha,ha8,hC,hest⟩ := contour_and_edges
  refine ⟨a,C,ha,ha8,hC,?_⟩
  intro U b u hU hb hu
  let d := a/vkDen U
  let M := d⁻¹+stripBound C U
  have U0 : 0 ≤ U := by linarith
  have hd : 0<d := div_pos ha (lt_of_lt_of_le zero_lt_one (one_le_vkDen U0))
  have hd8 : d ≤ 1/8 := (div_le_self ha.le (one_le_vkDen U0)).trans ha8
  have hM : 0≤M := by
    have hlog := Real.log_nonneg (by linarith : 1≤U+2)
    have hden := one_le_vkDen U0
    dsimp [M,stripBound]; positivity
  obtain ⟨shift,edge⟩ := hest U hU
  let H := fun t => ∫ x in (1-d)..2, curve b u x t
  let V := fun x => ∫ t in (-U)..U, curve b u x t
  have id := shift (kernel b u) (kernel_diff b u)
  have hid : H (-U) - H U + I*V 2 - I*V (1-d) = 2*(Real.pi:ℂ)*I*kernel b u 1 := by
    simpa only [H,V,curve,point_eq,rectBI, point_re,point_im,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_I_re,Complex.mul_I_im,sub_zero,add_zero,zero_add,neg_zero] using id
  have ea : I*(V 2-2*(Real.pi:ℂ)*kernel b u 1) =
      I*V (1-d)+H U-H (-U) := by linear_combination hid
  have eabs : ‖V 2-2*(Real.pi:ℂ)*kernel b u 1‖ ≤ ‖V (1-d)‖+‖H U‖+‖H (-U)‖ := by
    calc
      _ = ‖I*V (1-d)+H U-H (-U)‖ := by rw [← ea,norm_mul,norm_I,one_mul]
      _ ≤ ‖I*V (1-d)+H U‖ + ‖H (-U)‖ := norm_sub_le _ _
      _ ≤ _ := by simpa only [norm_mul,norm_I,one_mul] using
            add_le_add (norm_add_le (I*V (1-d)) (H U)) (le_refl ‖H (-U)‖)
  have left : ‖V (1-d)‖ ≤ (Real.exp ((1-d)^2+b*(1-d))*M)*Real.sqrt Real.pi := by
    dsimp [V]
    rw [intervalIntegral.integral_of_le (by linarith)]
    simpa only [div_one] using bound_set (S := Ioc (-U) U) measurableSet_Ioc
      (F := curve b u (1-d)) (u := u) (v := 1) zero_lt_one
      (mul_nonneg (Real.exp_pos ((1-d)^2+b*(1-d))).le hM) (fun t ht => by
        have e := edge (point (1-d) t) (abs_le.mpr ⟨ht.1.le,ht.2⟩) le_rfl
          (by change 1-d ≤ 2; linarith) (Or.inl rfl)
        rw [curve,norm_mul,kernel_norm]
        simpa only [g, neg_one_mul,mul_right_comm _ M] using
          mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ Real.exp ((1-d)^2+b*(1-d))*Real.exp (-(t+u)^2)))
  have hor (t : ℝ) (ht : |t|=U) :
      ‖H t‖ ≤ (Real.exp (4+b*2-U^2/4)*M)*(1+d) := by
    have hr : 1-d ≤ 2 := by linarith
    have ht' : U/2 ≤ |t+u| := by linarith [abs_sub_abs_le_abs_add t u]
    have hs := sq_le_sq' (by linarith [abs_nonneg (t+u)] : -|t+u| ≤ U/2) ht'
    rw [sq_abs] at hs
    have bh (x : ℝ) (hx : x ∈ uIoc (1-d) 2) : ‖curve b u x t‖ ≤ Real.exp (4+b*2-U^2/4)*M := by
      rw [uIoc_of_le hr] at hx
      have e := edge (point x t) ht.le hx.1.le hx.2 (Or.inr ht)
      rw [curve,norm_mul,kernel_norm,← Real.exp_add]
      have hx2 : x^2 ≤ 2^2 := sq_le_sq' (by linarith [hx.1]) hx.2
      exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hx.2 hb])) e
        (norm_nonneg _) (Real.exp_pos _).le
    have he := intervalIntegral.norm_integral_le_of_norm_le_const bh
    rwa [abs_of_nonneg (sub_nonneg.mpr hr),show 2-(1-d)=1+d by ring] at he
  have top := hor U (abs_of_nonneg U0)
  have bot := hor (-U) (by simp [abs_of_nonneg U0])
  have split := integral_add_compl (f := curve b u 2) (s := Ioc (-U) U) measurableSet_Ioc (right_int b u)
  rw [← intervalIntegral.integral_of_le (by linarith : -U ≤ U)] at split
  change V 2 + _ = ∫ t, kernel b u (point 2 t)*density (point 2 t) at split
  rw [right_inversion] at split
  rw [← split,add_sub_right_comm]
  have endbd := norm_add_le (V 2 - 2*(Real.pi:ℂ)*kernel b u 1) (∫ t in (Ioc (-U) U)ᶜ, curve b u 2 t)
  exact endbd.trans (add_le_add (eabs.trans (by linarith)) (tail hU hu))

end MR2016

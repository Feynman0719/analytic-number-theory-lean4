import Growth
import Window
noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory
open scoped Interval
namespace Fourth
def F (N : ℕ) (s : ℂ) := W N s * (phase s * err N s)^2
theorem F_diff (N : ℕ) {s : ℂ} (hx : 1/2 ≤ s.re) (hx' : s.re ≤ 3/2) (hy : 1 ≤ s.im) :
    DifferentiableAt ℂ (F N) s := by
  have hs : s ≠ 1 := fun he => by norm_num [he] at hy
  exact (W_diff N hx hx').mul (((phase_diff (by linarith)).mul
    (((differentiableAt_riemannZeta hs).pow 2).sub ((P_diff N).differentiableAt))).pow 2)
theorem budget_one {N : ℕ} (hN : 1≤N) : 1≤budget N := by
  have hl := Real.log_nonneg (show (1:ℝ)≤N by exact_mod_cast hN)
  unfold budget
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_exp (by norm_num)) (one_le_pow₀ (by linarith))
private theorem right_norm (N : ℕ) {t : ℝ} (hN : 1≤N) (ht : t∈Icc 1 (2*(N:ℝ))) :
    ‖F N (line (3/2) t)‖ ≤ (5*(N:ℝ))^2*‖err N (line (3/2) t)‖^2 := by
  have nr : (1:ℝ)≤N := by exact_mod_cast hN
  rw [F,norm_mul,norm_pow,norm_mul,mul_pow]
  apply (mul_le_of_le_one_left (by positivity) (W_le N (by norm_num [line]) (by norm_num [line]))).trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [phase_right,div_le_iff₀ (by positivity)]
  have := norm_sub_le (1:ℂ) (line (3/2) t)
  have hz := Complex.norm_le_abs_re_add_abs_im (line (3/2) t)
  norm_num [line,abs_of_nonneg (show 0≤t by linarith [ht.1])] at hz this ⊢
  nlinarith [ht.2,mul_nonneg (show (0:ℝ)≤N by positivity) (show 0≤Real.pi-3 from by linarith [Real.pi_gt_three])]

theorem vertical (N : ℕ) {x A B : ℝ} (hx : 1/2≤x) (hx' : x≤3/2) (hA : 1≤A) (_hB : A≤B) :
    ContinuousOn (fun t => F N (line x t)) (Icc A B) := by
  intro t ht
  exact ((F_diff N (s:=line x t) hx hx' (hA.trans ht.1)).continuousAt.comp
    (show ContinuousAt (line x) t by simp only [funext (line_eq x)]; fun_prop)).continuousWithinAt

theorem contour_mean : ∃ C : ℝ, 0<C ∧ ∀ (N : ℕ), 1≤N →
    ‖∫ t in (1:ℝ)..2*N, F N (line (1/2) t)‖ ≤ C*N*budget N := by
  obtain ⟨B,hB,edge⟩ := edge_growth
  obtain ⟨C,hC,tail⟩ := tail_mean
  let D := (Real.cos 1)⁻¹^32
  have hD : 0<D := by dsimp [D]; positivity [Real.cos_one_pos]
  refine ⟨2*B*(Real.exp 12+D)+25*C,by positivity,?_⟩
  intro N hN
  have nr : (1:ℝ)≤N := by exact_mod_cast hN
  have ord : (1:ℝ)≤2*N := by linarith
  let Q := (N:ℝ)*budget N
  have hQ : 1≤Q := one_le_mul_of_one_le_of_one_le nr (budget_one hN)
  let low := ∫ x in (1/2:ℝ)..3/2, F N (line x 1)
  let high := ∫ x in (1/2:ℝ)..3/2, F N (line x (2*N))
  let right := ∫ t in (1:ℝ)..2*N, F N (line (3/2) t)
  let left := ∫ t in (1:ℝ)..2*N, F N (line (1/2) t)
  have hol := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (F N)
    (line (1/2) 1) (line (3/2) (2*N)) (by
      intro z hz
      change z.re ∈ [[(1/2:ℝ),3/2]] ∧ z.im ∈ [[(1:ℝ),2*N]] at hz
      rw [uIcc_of_le (by norm_num),uIcc_of_le ord] at hz
      exact (F_diff N hz.1.1 hz.1.2 hz.2.1).differentiableWithinAt)
  have eq : I*left=low-high+I*right := by
    apply eq_of_sub_eq_zero
    dsimp only [low,high,right,left]
    simp_rw [line_eq]
    change _ - _ + I * _ - I * _ = 0 at hol
    simp only [line] at hol
    linear_combination -hol
  have tri : ‖left‖≤‖low‖+‖high‖+‖right‖ := by
    calc
      _ = ‖I*left‖ := by simp
      _ = _ := congrArg norm eq
      _ ≤ ‖low-high‖+‖I*right‖ := norm_add_le _ _
      _ ≤ _ := by simpa using add_le_add_right (norm_sub_le low high) ‖right‖
  have lowbd : ‖low‖≤B*Real.exp 12*(1+Q) := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B*Real.exp 12*(1+Q)) ?_).trans_eq (by norm_num)
    intro x hx
    rw [uIoc_of_le (by norm_num : (1/2:ℝ)≤3/2)] at hx
    rw [F,norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) (W_le N hx.1.le hx.2)).trans
    simpa only [line,mul_one,Q] using edge N hN (line x 1) hx.1.le hx.2 le_rfl
  have highbd : ‖high‖≤ D*B*(1+Q) := by
    apply (intervalIntegral.norm_integral_le_of_norm_le_const (C:=D*B*(1+Q)) ?_).trans_eq (by norm_num)
    intro x hx
    rw [uIoc_of_le (by norm_num : (1/2:ℝ)≤3/2)] at hx
    rw [F,norm_mul]
    apply (mul_le_mul (W_top N hx.1.le hx.2) (edge N hN _ hx.1.le hx.2 ord) (norm_nonneg _) (by positivity [Real.cos_one_pos])).trans
    change D*Real.exp (-32*N)*(B*Real.exp (12*(2*N))*(1+Q)) ≤ _
    have h : Real.exp (-32*N)*Real.exp (12*(2*N)) ≤ 1 := by
      rw [← Real.exp_add,Real.exp_le_one_iff]; linarith
    calc
      _ = (D*B*(1+Q))*(Real.exp (-32*N)*Real.exp (12*(2*N))) := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) h
  have rightbd : ‖right‖≤25*C*Q := by
    apply (intervalIntegral.norm_integral_le_integral_norm ord).trans
    have contErr : Continuous (fun t => err N (line (3/2) t)) := by
      apply continuous_iff_continuousAt.mpr; intro t
      have nz : line (3/2) t ≠ 1 := fun he => by have := congrArg Complex.re he; norm_num [line] at this
      exact ((((differentiableAt_riemannZeta nz).pow 2).sub ((P_diff N).differentiableAt)).continuousAt.comp
        (by simp only [funext (line_eq (3/2))]; fun_prop))
    apply (intervalIntegral.integral_mono_on ord ((vertical N (by norm_num) (by norm_num) le_rfl ord).norm.intervalIntegrable_of_Icc ord)
      ((continuous_const.mul (contErr.norm.pow 2)).intervalIntegrable _ _) (fun t ht => right_norm N hN ht)).trans
    simp only [Pi.mul_apply,Pi.pow_apply]
    rw [intervalIntegral.integral_const_mul]
    calc
      _ = (25*(N:ℝ))*((N:ℝ)*∫ t in (1:ℝ)..2*N, ‖err N (line (3/2) t)‖^2) := by ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_left (tail N hN) (show 0≤25*(N:ℝ) by positivity)
        dsimp [Q]; linarith
  apply tri.trans
  change _ ≤ (2*B*(Real.exp 12+D)+25*C)*N*budget N
  rw [mul_assoc _ (N:ℝ)]; change _ ≤ _*Q
  nlinarith [mul_nonneg (mul_nonneg hB.le (Real.exp_pos 12).le) (sub_nonneg.mpr hQ),
    mul_nonneg (mul_nonneg hD.le hB.le) (sub_nonneg.mpr hQ)]

#print axioms right_norm
end Fourth

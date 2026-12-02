import Phase
noncomputable section
set_option autoImplicit false
open Complex Set MeasureTheory
namespace Fourth
private def D (N : ℕ) (s : ℂ) := 1+cexp (-I*(s-1/2)-N)
def W (N : ℕ) (s : ℂ) := ((D N s)⁻¹)^32
def w (N : ℕ) (t : ℝ) := ((1+Real.exp (t-N))⁻¹)^32
private theorem denom (N : ℕ) (s : ℂ) (hx : 1/2 ≤ s.re) (hx' : s.re ≤ 3/2) :
    1+Real.exp (s.im-N)*Real.cos 1 ≤ ‖D N s‖ := by
  apply le_trans _ (Complex.re_le_norm _)
  have id : (-I*(s-1/2)-(N:ℂ)).re = s.im-N := by simp
  have im : (-I*(s-1/2)-(N:ℂ)).im = -(s.re-1/2) := by simp
  rw [D,add_re,one_re,Complex.exp_re,id,im,Real.cos_neg]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_gt_three]) (by linarith)
private theorem denom_one (N : ℕ) (s : ℂ) (hx : 1/2 ≤ s.re) (hx' : s.re ≤ 3/2) :
    1≤‖D N s‖ := (le_add_of_nonneg_right (mul_nonneg (Real.exp_pos _).le Real.cos_one_pos.le)).trans (denom N s hx hx')
theorem W_diff (N : ℕ) {s : ℂ} (hx : 1/2 ≤ s.re) (hx' : s.re≤3/2) :
    DifferentiableAt ℂ (W N) s := by
  have nz : D N s≠0 := norm_ne_zero_iff.mp (by linarith [denom_one N s hx hx'])
  exact ((show DifferentiableAt ℂ (D N) s by unfold D; fun_prop).inv nz).pow 32
theorem W_le (N : ℕ) {s : ℂ} (hx : 1/2 ≤ s.re) (hx' : s.re≤3/2) : ‖W N s‖ ≤ 1 := by
  rw [W,norm_pow,norm_inv]; exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (denom_one N s hx hx'))
theorem W_top (N : ℕ) {x : ℝ} (hx : 1/2≤x) (hx' : x≤3/2) :
    ‖W N (line x (2*N))‖ ≤ (Real.cos 1)⁻¹^32*Real.exp (-32*N) := by
  let s := line x (2*N)
  have h := denom N s hx hx'
  have eq : s.im-(N:ℝ)=N := by dsimp [s,line];ring
  rw [eq] at h
  have hp := mul_pos (Real.exp_pos (N:ℝ)) Real.cos_one_pos
  have hh := inv_anti₀ hp (show Real.exp (N:ℝ)*Real.cos 1≤‖D N s‖ by linarith)
  change ‖W N s‖ ≤ _
  rw [W,norm_pow,norm_inv]
  apply (pow_le_pow_left₀ (by positivity) hh 32).trans_eq
  rw [mul_inv,mul_pow,← Real.exp_neg,← Real.exp_nat_mul]; push_cast; ring_nf
theorem W_center (N : ℕ) (t : ℝ) : W N (line (1/2) t) = (w N t:ℂ) := by
  have eq : -I*(line (1/2) t-1/2)-(N:ℂ) = ((t-(N:ℝ):ℝ):ℂ) := by apply Complex.ext <;> simp [line]
  simp only [W,D,eq,w,ofReal_pow,ofReal_inv,ofReal_add,ofReal_one,ofReal_exp]
theorem w_bounds (N : ℕ) (t : ℝ) : 0≤w N t ∧ w N t≤1 := by
  refine ⟨by dsimp [w];positivity,?_⟩
  unfold w
  apply pow_le_one₀ (by positivity)
  apply inv_le_one_of_one_le₀
  linarith [Real.exp_pos (t-N)]
theorem w_lower (N : ℕ) {t : ℝ} (ht : t≤N) : (1/2:ℝ)^32 ≤ w N t := by
  apply pow_le_pow_left₀ (by norm_num)
  have h := Real.exp_le_one_iff.mpr (sub_nonpos.mpr ht)
  rw [one_div]
  apply inv_anti₀ (by positivity); linarith

#print axioms D
#print axioms denom
#print axioms denom_one
end Fourth

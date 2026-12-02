import Affine
import Square
import BoxZero
import DHCompletion
noncomputable section
open Complex Set
namespace RMap
open G
def intercept := val (sumG A 30)
def gradient := val (sumG B 30)
lemma intercept_small : ‖intercept‖ < 1/10000 := by
  refine (norm_le_size _).trans_lt ?_
  have h := (Rat.cast_lt (K := ℝ)).mpr totals.1
  push_cast at h; exact h
lemma gradient_large : 4/5 < ‖gradient‖ := by
  refine lt_of_lt_of_le ?_ ((le_abs_self _).trans (Complex.abs_re_le_norm gradient))
  change 4/5 < ((sumG B 30).1:ℝ)
  have h := (Rat.cast_lt (K := ℝ)).mpr totals.2.1
  push_cast at h; exact h
lemma linear_model (d : ℂ) (hd : ‖d‖≤1/20) :
    ‖trunc (center+d) - (intercept+gradient*d)‖ ≤ 6/100000 + 2*‖d‖^2 := by
  unfold trunc intercept gradient
  rw [val_sumG,val_sumG,Finset.sum_mul,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine (norm_sum_le ..).trans ?_
  have hh := Finset.sum_le_sum (s := Finset.range 30) (fun i hi ↦ linear_row (n := i+1) (by omega) (Finset.mem_range.mp hi) d hd)
  simp only [Nat.cast_add_one] at hh
  refine hh.trans ?_
  rw [Finset.sum_add_distrib,← Finset.sum_mul]
  have h : ((∑ i ∈ Finset.range 30, K (i+1):ℚ):ℝ) < ((2:ℚ):ℝ) := Rat.cast_lt.mpr totals.2.2
  push_cast at h
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_ofNat]
  linarith [mul_le_mul_of_nonneg_right h.le (sq_nonneg ‖d‖)]
theorem center_budget : ‖f kMinus center‖ < 9/1000 := by
  have hcl := squareClosure (subset_closure center_mem)
  obtain ⟨h1,h2⟩ := square_domain hcl
  have ht := tailBudget h1 h2
  have h := linear_model 0 (by norm_num)
  simp only [add_zero,mul_zero,norm_zero,zero_pow (by decide : 2≠0)] at h
  have h3 := norm_sub_le_norm_sub_add_norm_sub (f kMinus center) (trunc center) 0
  have h4 := norm_sub_le_norm_sub_add_norm_sub (trunc center) intercept 0
  simp only [sub_zero] at h3 h4
  linarith [intercept_small]
theorem boundary_budget {s : ℂ} (hs : s ∈ frontier square) : 14/1000 < ‖f kMinus s‖ := by
  have hcl := squareClosure hs.1
  obtain ⟨hr,hd⟩ := square_dist hcl
  obtain ⟨h1,h2⟩ := square_domain hcl
  have ht := tailBudget h1 h2
  have hl := linear_model (s-center) hd
  rw [add_sub_cancel] at hl
  have h3 := norm_sub_le_norm_sub_add_norm_sub (gradient*(s-center)) (-intercept) 0
  have h4 := norm_sub_le_norm_sub_add_norm_sub (intercept+gradient*(s-center)) (trunc s) 0
  have h5 := norm_sub_le_norm_sub_add_norm_sub (trunc s) (f kMinus s) 0
  simp only [sub_zero,sub_neg_eq_add,norm_neg] at h3 h4 h5
  rw [norm_mul,add_comm (gradient*(s-center)) intercept] at h3
  rw [norm_sub_rev] at ht hl
  have hgrad := mul_le_mul_of_nonneg_right gradient_large.le (norm_nonneg (s-center))
  have hh := frontier_dist hs
  have hpos := mul_nonneg (sub_nonneg.mpr hh)
    (show 0≤4/5-2*(‖s-center‖+1/32) by linarith)
  nlinarith only [h3,h4,h5,ht,hl,hgrad,hpos,intercept_small]
theorem f2_zero : ∃ ρ ∈ square, f (slope (-1)) ρ = 0 ∧ 2 < ρ.re := by
  obtain ⟨z,hz,hzero⟩ := boxZero square_bounded center_mem
    ((ZMod.differentiable_LFunction_of_sum_zero (oddCoeff kMinus).sum_eq_zero).diffContOnCl)
    (by norm_num : (0:ℝ)<1/100) (lt_trans center_budget (by norm_num))
    (fun _ h ↦ le_trans (by norm_num : (1:ℝ)/100≤14/1000) (boundary_budget h).le)
  refine ⟨z,hz,hzero,?_⟩
  linarith [(square_domain (squareClosure (subset_closure hz))).1]
end RMap

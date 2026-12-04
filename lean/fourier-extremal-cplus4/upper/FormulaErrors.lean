import ElementaryErrors
open Real MeasureTheory
noncomputable section
namespace SplineGap
def rawZeroError (δ : ℝ) := wSecond/(2*π^2) +
  2*π*(0.15*δ*logDerivative + (3*δ+0.15*(δ*log (1/δ)))*totalDerivative)

theorem scaledZeroError {u : ℝ} (hp : 0<u) (hu : u ≤ 0.00000002) :
    rawZeroError (u/(2*π)) ≤ zeroError := by
  let δ := u/(2*π)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hd' : δ ≤ 0.00000001 := by
    dsimp [δ]; rw [div_le_iff₀ (by positivity)]
    linarith [Real.pi_gt_d20]
  have hlog : log 100000000 ≤ 19 := by
    apply (Real.log_le_iff_le_exp (by norm_num)).2
    have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2.7)
      (show (2.7:ℝ)≤exp 1 by linarith [Real.exp_one_gt_d9]) 19
    rw [←Real.exp_nat_mul] at h
    norm_num at h
    linarith
  have he := log_le_sub_one_of_pos (show 0 < 0.00000001/δ by positivity)
  have hprod := mul_le_mul_of_nonneg_left he hd.le
  have hcancel : δ*(0.00000001/δ) = 0.00000001 := by field_simp
  have hid : 1/δ = 100000000*(0.00000001/δ) := by ring
  have hδ : δ*log (1/δ) ≤ 0.0000002 := by
    rw [hid,log_mul (by norm_num) (by positivity)]
    nlinarith only [hcancel,hprod,hd',mul_le_mul_of_nonneg_left hlog hd.le]
  have hw0 : 0 ≤ wZero := integral_nonneg (fun _ => abs_nonneg _)
  have hw1 : 0 ≤ wFirst := integral_nonneg (fun _ => abs_nonneg _)
  have hw2 : 0 ≤ wSecond := integral_nonneg (fun _ => abs_nonneg _)
  have hr : 0 ≤ radius := by norm_num [radius]
  have hl : 0 ≤ logDerivative := by unfold logDerivative; positivity
  have ht : 0 ≤ totalDerivative := by unfold totalDerivative; positivity
  change rawZeroError δ ≤ zeroError
  unfold rawZeroError zeroError
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) hl)
    (mul_le_mul_of_nonneg_right (by linarith) ht)

def mainError (Y u : ℝ) := Y*wZero*(radius*u/2)^2
def trivialError (b u : ℝ) := u*wZero/(b^(5/2:ℝ)*(1-1/b^2))

theorem mainErrorBound {Y u : ℝ} (hu : 0 ≤ u) (hy : 0 ≤ Y) (hu' : u ≤ 0.00000002)
    (hYu : Y*u ≤ 0.000001) : mainError Y u ≤ 0.000001 := by
  have hw : wZero ≤ 1.004 := by unfold wZero; linarith [norm0Bound]
  have h := mul_le_mul_of_nonneg_right (mul_le_mul hYu hu' hu (by norm_num)) (by norm_num : (0:ℝ)≤1.004)
  have h' := mul_le_mul_of_nonneg_left hw (show 0 ≤ Y*u*u by positivity)
  unfold mainError radius
  nlinarith only [h,h']

theorem trivialErrorBound {b u : ℝ} (hb : 2 ≤ b) (hu : 0 ≤ u) (hu' : u ≤ 0.00000002) :
    trivialError b u ≤ 0.000001 := by
  have hw : wZero ≤ 1.004 := by unfold wZero; linarith [norm0Bound]
  have hr : 1 ≤ b^(5/2:ℝ) := one_le_rpow (by linarith) (by norm_num)
  have hinv : 1/b^2 ≤ 1/4 := by
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ)≤2) hb]
  have hden := mul_le_mul hr (show 3/4 ≤ 1-1/b^2 by linarith) (by norm_num) (by positivity)
  unfold trivialError
  rw [div_le_iff₀ (by nlinarith only [hden])]
  nlinarith only [hden,mul_le_mul_of_nonneg_left hw hu,hu']
end SplineGap

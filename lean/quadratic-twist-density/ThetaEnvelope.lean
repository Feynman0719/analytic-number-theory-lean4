import QuadTwistThetaMean
import Mathlib.Analysis.Complex.ExponentialBounds
open Real Set
namespace QuadTwistZeroDetect

private theorem term_exp (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (n : ℕ+) {u : ℝ} (hu : 0 < u) :
    ‖c n * (QuadTwist.gaussianMonomial j ((n : ℝ)*u) : ℝ)‖ ≤ 3 * exp (-u)^(n : ℕ) := by
  let x := (n : ℝ)*u
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hj : x ^ j.val ≤ exp x := by
    fin_cases j <;> simp
    · exact hx
    · linarith [add_one_le_exp x]
  have he : x + -π*x^2 ≤ 1-x := by
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.two_le_pi) (sq_nonneg x), sq_nonneg (x-1)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  change ‖c n‖ * |x ^ j.val * exp (-π*x^2)| ≤ _
  rw [abs_of_nonneg (mul_nonneg (pow_nonneg hx _) (exp_pos _).le)]
  calc
    _ ≤ 1 * (exp x * exp (-π*x^2)) := by gcongr; exact hc _
    _ ≤ exp (1-x) := by rw [one_mul, ← Real.exp_add]; exact Real.exp_le_exp.mpr he
    _ = exp 1 * exp (-u)^(n:ℕ) := by rw [sub_eq_add_neg,exp_add, ← exp_nat_mul]; simp [x]
    _ ≤ _ := by gcongr; exact exp_one_lt_three.le

/-- The geometric envelope is integrable at the right edge after restoring the Mellin weight. -/
theorem norm_theta_le_exp (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    {u : ℝ} (hu : 0 < u) :
    ‖QuadTwist.thetaSeries j c u‖ ≤ √u * (3 / (exp u - 1)) := by
  let r := exp (-u)
  have hr : 0 ≤ r := (exp_pos _).le
  have hr' : r < 1 := exp_lt_one_iff.mpr (by linarith)
  have hs := (summable_geometric_of_lt_one hr hr').mul_left (3:ℝ)
  have hp : Summable (fun n : ℕ+ ↦ 3*r^(n:ℕ)) := summable_pnat_iff_summable_nat.mpr hs
  have hn := hp.of_nonneg_of_le (fun n ↦ norm_nonneg _) (term_exp j hc (u := u) · hu)
  rw [QuadTwist.thetaSeries, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  apply (norm_tsum_le_tsum_norm hn).trans
  apply (hn.tsum_mono hp (term_exp j hc (u := u) · hu)).trans_eq
  rw [tsum_pnat_eq_tsum_succ (f := fun n ↦ 3*r^n)]
  simp_rw [pow_succ, ← mul_assoc]
  rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hr hr']
  dsimp [r]
  rw [Real.exp_neg]
  have he : 1 < exp u := one_lt_exp_iff.mpr hu
  field_simp

theorem norm_theta_le_three_div_sqrt (j : Fin 2) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    {u : ℝ} (hu : 0 < u) : ‖QuadTwist.thetaSeries j c u‖ ≤ 3 / √u := by
  apply (norm_theta_le_exp j hc hu).trans
  have he := Real.add_one_le_exp u
  calc
    _ ≤ √u * (3/u) := by gcongr; linarith
    _ = _ := by field_simp [(sqrt_pos.mpr hu).ne',hu.ne']; nlinarith [sq_sqrt hu.le]

end QuadTwistZeroDetect

import ThetaSum

noncomputable section
open Real Set MeasureTheory Filter
open scoped Topology
namespace Newman

private theorem point_envelope (a : ℝ) (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    (|thetaMode (n+1) u| + |thetaD (n+1) u|) * Real.exp (a*u) ≤
    (200*Real.exp ((a+2)^2)*Real.exp (-u)) * Real.exp (-(n:ℝ)) := by
  have h := theta_jet_bound (n+1) u
  have hx : 1 ≤ Real.exp (4*u) := Real.one_le_exp (by positivity)
  have hn : ((n:ℝ)+1)^2 ≥ n+1 := by nlinarith [sq_nonneg (n:ℝ)]
  have ha : thetaArgument (n+1) u /2 ≥ n + Real.exp (4*u)/2 := by
    unfold thetaArgument
    push_cast
    nlinarith [mul_le_mul_of_nonneg_right hn (Real.exp_nonneg (4*u)),
      mul_le_mul_of_nonneg_left hx (by positivity : (0:ℝ) ≤ n),
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (by positivity : 0 ≤ ((n:ℝ)+1)^2*Real.exp (4*u))]
  calc
    _ ≤ (200*Real.exp u * Real.exp (-thetaArgument (n+1) u/2)) * Real.exp (a*u) :=
      mul_le_mul_of_nonneg_right (by linarith [abs_nonneg (thetaE (n+1) u)]) (by positivity)
    _ = 200*Real.exp (u-thetaArgument (n+1) u/2+a*u) := by rw [Real.exp_add,sub_eq_add_neg,Real.exp_add]; ring_nf
    _ ≤ 200*Real.exp ((a+2)^2-u-n) := by
      apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
      nlinarith [Real.quadratic_le_exp_of_nonneg (show 0 ≤ 4*u by positivity), sq_nonneg (a+2-u)]
    _ = _ := by simp only [sub_eq_add_neg, Real.exp_add]; ring

theorem theta_decay (a : ℝ) : ∃ C : ℝ, ∀ u : ℝ, 0 ≤ u →
    |thetaTail u| * Real.exp (a*u) ≤ C * Real.exp (-u) ∧
    |thetaSlope u| * Real.exp (a*u) ≤ C * Real.exp (-u) := by
  let K := ∑' n : ℕ, Real.exp (-(n:ℝ))
  refine ⟨(200*Real.exp ((a+2)^2))*K,?_⟩
  intro u hu
  let A := 200*Real.exp ((a+2)^2)*Real.exp (-u)
  have bound (f : ℕ → ℝ)
      (hf : ∀ n, |f n| ≤ |thetaMode (n+1) u| + |thetaD (n+1) u|) :
      |∑' n, f n| * Real.exp (a*u) ≤ 200*Real.exp ((a+2)^2)*K*Real.exp (-u) := by
    have h (n : ℕ) : ‖f n * Real.exp (a*u)‖ ≤ A * Real.exp (-(n:ℝ)) := by
      rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (hf n) (by positivity)).trans (point_envelope a n hu)
    have hs := Real.summable_exp_neg_nat.mul_left A
    rw [← abs_of_pos (Real.exp_pos (a*u)),← abs_mul, ← tsum_mul_right,← Real.norm_eq_abs]
    calc
      _ ≤ ∑' n, ‖f n * Real.exp (a*u)‖ := norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hs)
      _ ≤ ∑' n : ℕ, A * Real.exp (-(n:ℝ)) :=
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hs).tsum_le_tsum h hs
      _ = _ := by rw [tsum_mul_left]; unfold A K; ring
  constructor
  · rw [← (thetaTail_hasSum u).tsum_eq]
    apply bound
    intro n
    linarith [abs_nonneg (thetaD (n+1) u)]
  · apply bound
    intro n
    linarith [abs_nonneg (thetaMode (n+1) u)]

end Newman

import KernelBounds

noncomputable section
open Real
namespace Newman

def thetaArgument (n : ℕ) (u : ℝ) : ℝ := π * (n:ℝ)^2 * Real.exp (4*u)

def thetaMode (n : ℕ) (u : ℝ) : ℝ := Real.exp (u - thetaArgument n u)

private theorem arg_deriv (n : ℕ) (u : ℝ) :
    HasDerivAt (thetaArgument n) (4*thetaArgument n u) u := by
  unfold thetaArgument
  convert (((hasDerivAt_id u).const_mul 4).exp.const_mul (π * (n:ℝ)^2)) using 1 <;> simp ; ring

theorem thetaMode_deriv (n : ℕ) (u : ℝ) :
    HasDerivAt (thetaMode n) ((1-4*thetaArgument n u)*thetaMode n u) u := by
  unfold thetaMode
  simpa only [Pi.sub_apply, id_eq, mul_comm] using ((hasDerivAt_id u).sub (arg_deriv n u)).exp

theorem mode_second_derivative (n : ℕ) (u : ℝ) :
    deriv (deriv (thetaMode n)) u - thetaMode n u = 8 * mode n u := by
  have eq : deriv (thetaMode n) = fun x => (1-4*thetaArgument n x)*thetaMode n x :=
    funext (fun x => (thetaMode_deriv n x).deriv)
  have hd := (((hasDerivAt_const u (1:ℝ)).sub ((arg_deriv n u).const_mul 4)).mul
    (thetaMode_deriv n u)).deriv
  simp only [Pi.mul_def, Pi.sub_def] at hd
  rw [eq, hd]
  unfold thetaMode thetaArgument mode
  rw [Real.exp_sub]
  rw [show 9*u = u+4*u+4*u by ring, show 5*u = u+4*u by ring]
  simp only [Real.exp_add, Real.exp_neg, neg_mul, div_eq_mul_inv]
  ring

end Newman

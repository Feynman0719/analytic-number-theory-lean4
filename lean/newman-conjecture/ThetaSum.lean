import ThetaReflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.SmoothSeries

noncomputable section
open Real Set
namespace Newman

def thetaD (n : ℕ) (u : ℝ) : ℝ := (1-4*thetaArgument n u)*thetaMode n u
def thetaE (n : ℕ) (u : ℝ) : ℝ := thetaMode n u + 8 * mode n u

private theorem d_deriv (n : ℕ) (u : ℝ) : HasDerivAt (thetaD n) (thetaE n u) u := by
  have h : DifferentiableAt ℝ (thetaD n) u := by unfold thetaD thetaArgument thetaMode; unfold thetaArgument; fun_prop
  have hd : deriv (thetaMode n) = thetaD n := funext (fun x => (thetaMode_deriv n x).deriv)
  have he := mode_second_derivative n u
  rw [hd] at he
  convert h.hasDerivAt using 1
  unfold thetaE
  linarith

private theorem e_poly (n : ℕ) (u : ℝ) :
    thetaE n u = (1-24*thetaArgument n u + 16*(thetaArgument n u)^2)*thetaMode n u := by
  unfold thetaE thetaMode mode thetaArgument
  rw [sub_eq_add_neg, Real.exp_add, show 9*u = u+4*u+4*u by ring, show 5*u = u+4*u by ring]
  simp only [Real.exp_add,neg_mul]
  ring

theorem theta_jet_bound (n : ℕ) (u : ℝ) :
    |thetaMode n u| + |thetaD n u| + |thetaE n u| ≤ 200*Real.exp u*Real.exp (-thetaArgument n u/2) := by
  rw [thetaD, e_poly, abs_mul,abs_mul,abs_of_pos (show 0 < thetaMode n u from Real.exp_pos _)]
  let a := thetaArgument n u
  have ha : 0 ≤ a := by unfold a thetaArgument; positivity
  have he := Real.add_one_le_exp (a/2)
  have he' := Real.quadratic_le_exp_of_nonneg (show 0 ≤ a/2 by positivity)
  have h1 := abs_sub (1:ℝ) (4*a)
  have h2 := abs_sub (1:ℝ) (24*a)
  have h3 := abs_add_le (1-24*a) (16*a^2)
  simp only [abs_one, abs_of_nonneg (show 0 ≤ 4*a by positivity),
    abs_of_nonneg (show 0 ≤ 24*a by positivity),abs_of_nonneg (show 0 ≤ 16*a^2 by positivity)] at *
  have hp : 1+|1-4*a|+|1-24*a+16*a^2| ≤ 200*Real.exp (a/2) := by linarith
  change _ ≤ 200*Real.exp u*Real.exp (-a/2)
  calc
    _ = (1+|1-4*a|+|1-24*a+16*a^2|)*Real.exp (u-a) := by change _ = _ * thetaMode n u; ring
    _ ≤ (200*Real.exp (a/2))*Real.exp (u-a) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by rw [mul_assoc,← Real.exp_add,mul_assoc,← Real.exp_add]; congr 2; ring

private def jetMass (b u : ℝ) (n : ℕ) := 200*Real.exp (u+1)*Real.exp (-(π*Real.exp (4*(b-1))/2)*(n:ℝ))

private theorem mass_sum (a b : ℝ) : Summable (jetMass a b) := by
  have h : 0 < π * Real.exp (4*(a-1))/2 := by positivity
  have summ := Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr h)
  apply (summ.mul_left (200*Real.exp (b+1))).congr
  intro n
  unfold jetMass
  rw [mul_comm (n:ℝ)]


private theorem jet_local (b : ℝ) (n : ℕ) {u : ℝ} (hu : u ∈ Ioo (b-1) (b+1)) :
    |thetaMode (n+1) u| + |thetaD (n+1) u| + |thetaE (n+1) u| ≤ jetMass b b n := by
  apply (theta_jet_bound _ _).trans
  apply mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hu.2.le) (by norm_num)) _ (by positivity) (by positivity)
  apply Real.exp_le_exp.mpr
  unfold thetaArgument
  have h := Real.exp_le_exp.mpr (show 4*(b-1) ≤ 4*u by linarith [hu.1])
  have hn : (n:ℝ) ≤ ((n:ℝ)+1)^2 := by nlinarith [sq_nonneg (n:ℝ)]
  push_cast
  nlinarith [mul_le_mul hn h (Real.exp_nonneg _) (by positivity),
    mul_le_mul_of_nonneg_left (mul_le_mul hn h (Real.exp_nonneg _) (by positivity)) Real.pi_pos.le]

def thetaSlope (u : ℝ) := ∑' n : ℕ, thetaD (n+1) u

theorem thetaTail_deriv (b : ℝ) : HasDerivAt thetaTail (thetaSlope b) b := by
  have hb : b ∈ Ioo (b-1) (b+1) := ⟨by linarith,by linarith⟩
  have eq : thetaTail = fun u => ∑' n : ℕ, thetaMode (n+1) u :=
    funext (fun u => (thetaTail_hasSum u).tsum_eq.symm)
  rw [eq]
  apply hasDerivAt_tsum_of_isPreconnected (mass_sum b b) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => thetaMode_deriv (n+1) y) _ hb (thetaTail_hasSum b).summable hb
  intro n y hy
  change |thetaD (n+1) y| ≤ _
  linarith [jet_local b n hy,abs_nonneg (thetaMode (n+1) y), abs_nonneg (thetaE (n+1) y)]

theorem thetaSlope_deriv (b : ℝ) : HasDerivAt thetaSlope (thetaTail b+8*Phi b) b := by
  have hb : b ∈ Ioo (b-1) (b+1) := ⟨by linarith,by linarith⟩
  have sd : Summable (fun n : ℕ => thetaD (n+1) b) := by
    apply Summable.of_norm_bounded (mass_sum b b)
    intro n
    change |thetaD (n+1) b| ≤ _
    linarith [jet_local b n hb,abs_nonneg (thetaMode (n+1) b),abs_nonneg (thetaE (n+1) b)]
  have hm := (summable_mode b).hasSum
  have hs := (hasSum_nat_add_iff' 1).2 hm
  have hzero : mode 0 b = 0 := by simp [mode]
  simp [hzero] at hs
  have sumE := (thetaTail_hasSum b).add (hs.mul_left 8)
  unfold Phi
  rw [← sumE.tsum_eq]
  apply hasDerivAt_tsum_of_isPreconnected (mass_sum b b) isOpen_Ioo isPreconnected_Ioo
    (fun n y _ => d_deriv (n+1) y) _ hb sd hb
  intro n y hy
  change |thetaE (n+1) y| ≤ _
  linarith [jet_local b n hy,abs_nonneg (thetaMode (n+1) y),abs_nonneg (thetaD (n+1) y)]

theorem thetaSlope_zero : thetaSlope 0 = -1/2 := by
  have h := thetaTail_deriv 0
  have hm := thetaTail_deriv (-(0:ℝ))
  have h' := (hm.comp 0 (hasDerivAt_neg (0:ℝ))).sub h
  have heq : (thetaTail ∘ Neg.neg - thetaTail) = Real.sinh := funext thetaTail_reflect
  simp only [neg_zero] at *
  rw [heq] at h'
  have e := h'.unique (Real.hasDerivAt_sinh 0)
  simp at e
  linarith

end Newman

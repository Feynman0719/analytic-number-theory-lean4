import Chirp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
open Real Finset
noncomputable section
namespace SplineGap.Dual.Witness
def scale : ℝ := 2^80
def midpoint : ℝ := 628318530717958647693/(2*10^20*131072)
def pair (a b : ℤ) : ℂ := ⟨a/scale,b/scale⟩
def seed : ℂ := pair 1208925819267373341105299 28976077829534096696
private def ph (x : ℝ) : ℂ := Complex.exp ((x:ℂ)*Complex.I)
private theorem phDist (x y : ℝ) : ‖ph x-ph y‖≤2*|x-y| := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp only [ph,Complex.sub_re,Complex.sub_im,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  linarith only [abs_cos_sub_cos_le x y,abs_sin_sub_sin_le x y]
theorem seedError : ‖seed-rotation 32768 1‖ ≤ 2/scale := by
  let t : ℂ := (midpoint:ℂ)*Complex.I
  let u := ∑ k ∈ range 6, t^k/k.factorial
  have tm : ‖t‖=midpoint := by unfold t; rw [norm_mul,Complex.norm_real,Complex.norm_I,mul_one,Real.norm_eq_abs,abs_of_nonneg (by unfold midpoint; positivity)]
  have e := Complex.exp_bound (x:=t) (n:=6) (by rw [tm]; norm_num [midpoint]) (by norm_num)
  change ‖ph midpoint-u‖ ≤ _ at e
  have er : ‖ph midpoint-u‖≤1/(10*scale) := by
    apply e.trans; rw [tm]; norm_num [midpoint,scale,Nat.factorial]
  have tab : ‖seed-u‖≤1/scale := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    norm_num [seed,pair,scale,u,t,midpoint,Finset.sum_range_succ,Nat.factorial,Complex.mul_re,Complex.mul_im,pow_succ]
  have dt : |midpoint-π/131072| ≤ 1/(4*scale) := by
    rw [abs_le]; constructor <;> unfold midpoint scale <;> linarith only [pi_gt_d20,pi_lt_d20]
  have ep := phDist midpoint (π/131072)
  have hrot : rotation 32768 1=ph (π/131072) := by norm_num [rotation,ph]
  rw [hrot]
  have pp := dist_triangle seed u (ph midpoint)
  have pp' := dist_triangle seed (ph midpoint) (ph (π/131072))
  simp only [dist_eq_norm] at pp pp'
  rw [norm_sub_rev u (ph midpoint)] at pp
  norm_num [scale] at er tab dt ⊢
  linarith
end SplineGap.Dual.Witness

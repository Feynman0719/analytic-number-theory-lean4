import TailNumbers
import TailSymmetric
namespace PrimeTail
open Real
noncomputable section

def step (a r : ℝ) := -2*log r/a

theorem step_pos {a r : ℝ} (ha : 0<a) (hr : 0<r) (hr1 : r<1) : 0 < step a r := by
  unfold step
  exact div_pos (mul_pos_of_neg_of_neg (by norm_num) (Real.log_neg hr hr1)) ha

theorem grid_green {a r : ℝ} (ha : 0<a) (hr : 0<r) (hr1 : r<1) (n : ℕ) :
    green a (n*step a r) = (r^2)^n := by
  rw [green,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (step_pos ha hr hr1).le)]
  have he : -a*(n*step a r) = (n:ℝ)*(2*log r) := by unfold step; field_simp
  rw [he,Real.exp_nat_mul,show (2:ℝ)*log r = (2:ℕ)*log r by norm_num,Real.exp_nat_mul,Real.exp_log hr]

def primalA : ℝ := 49/20
def primalR : ℝ := 965239147/1000000000
def dualA : ℝ := 2449/1000
def dualR : ℝ := 482626543/500000000

theorem grid_primal_width : halfWidth ≤ 12 * step primalA primalR := by
  have h : (965239147:ℝ)^(4*12*20)*2^49 ≤ 1000000000^(4*12*20) := by exact_mod_cast Data.grid_primal
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hl
  unfold halfWidth step primalA primalR
  rw [Real.log_div (by norm_num) (by norm_num)]
  norm_num1 at hl
  linarith

theorem grid_dual_width : 12 * step dualA dualR ≤ halfWidth := by
  have h : (482626543:ℝ)^(4*12*1000)*2^2449 ≥ 500000000^(4*12*1000) := by exact_mod_cast Data.grid_dual
  have hl := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hl
  unfold halfWidth step dualA dualR
  rw [Real.log_div (by norm_num) (by norm_num)]
  norm_num1 at hl
  linarith

theorem weighted_geometric (q : ℚ) (cs : List ℤ) (n : ℕ) :
    weighted cs (fun k => (q:ℝ)^k) n = (q:ℝ)^n*(Data.ratEval q cs : ℚ) := by
  induction cs generalizing n with
  | nil => simp [weighted, Data.ratEval]
  | cons c cs ih =>
    simp only [weighted,Data.ratEval,ih,pow_succ,Rat.cast_add,Rat.cast_mul,Rat.cast_intCast]
    ring

theorem weighted_lower (cs : List ℤ) (f : ℕ → ℝ) (n k : ℕ)
    (hpos : ∀ j ∈ cs, 0 ≤ j) (hf : ∀ i, 0 ≤ f i) (hone : ∀ i, n ≤ i → i < n+k → 1 ≤ f i) :
    ((cs.take k).sum : ℤ) ≤ weighted cs f n := by
  induction cs generalizing n k with
  | nil => simp [weighted]
  | cons c cs ih =>
    have hc : (0:ℝ) ≤ c := by exact_mod_cast hpos c (by simp)
    have htail : ∀ j ∈ cs, 0 ≤ j := fun j hj => hpos j (by simp [hj])
    cases k with
    | zero =>
      simp only [List.take_zero,List.sum_nil,Int.cast_zero,weighted]
      have hh := ih (n+1) 0 htail (fun i hi hj => by omega)
      simp only [List.take_zero,List.sum_nil,Int.cast_zero] at hh
      exact add_nonneg (mul_nonneg hc (hf _)) hh
    | succ k =>
      simp only [List.take_succ_cons,List.sum_cons,Int.cast_add,weighted]
      have h1 := hone n le_rfl (by omega)
      have h2 := ih (n+1) k htail (fun i hi hj => hone _ (by omega) (by omega))
      exact add_le_add (le_mul_of_one_le_right hc h1) h2
end
end PrimeTail

import Detector
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

noncomputable section
set_option autoImplicit false
open Complex Set Metric ArithmeticFunction
open scoped BigOperators ComplexConjugate
namespace Ingham

private def term (n : ℕ) (s : ℂ) := exp (-(Real.log n : ℂ)*s)

/-- Cutoff X+1, including the constant n=1 term explicitly. -/
def mollifier (X : ℕ) (s : ℂ) :=
  1 + ∑ k ∈ Finset.range X, (moebius (k+2) : ℂ) * term (k+2) s

theorem mollifier_analytic (X : ℕ) (s : ℂ) : AnalyticAt ℂ (mollifier X) s := by
  unfold mollifier term
  fun_prop

private theorem term_norm {n : ℕ} (hn : 0 < n) (s : ℂ) :
    ‖term n s‖ = (n : ℝ) ^ (-s.re) := by
  rw [term, norm_exp, Real.rpow_def_of_pos (by exact_mod_cast hn)]
  congr 1
  simp only [neg_re,ofReal_re,ofReal_im,mul_re,zero_mul,sub_zero,neg_mul,mul_neg]

private theorem coeff_le (n : ℕ) : ‖(moebius n : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_intCast]
  exact_mod_cast abs_moebius_le_one

theorem mollifier_bound (X : ℕ) {s : ℂ} (hs : 0 ≤ s.re) : ‖mollifier X s‖ ≤ 1+X := by
  apply (norm_add_le _ _).trans
  rw [norm_one]
  apply add_le_add_right
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range X, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul,term_norm (by omega)]
      apply (mul_le_of_le_one_left (by positivity) (coeff_le _)).trans
      apply Real.rpow_le_one_of_one_le_of_nonpos _ (by linarith)
      exact_mod_cast (show 1 ≤ k+2 by omega)
    _ = _ := by simp

private def major (k : ℕ) : ℝ := 1/(k+2:ℝ)^2

private theorem major_sum : HasSum major (Real.pi^2/6-1) := by
  let g : ℕ → ℝ := fun n => 1/(n:ℝ)^2
  have hg : HasSum g (Real.pi^2/6) := hasSum_zeta_two
  have hh := hg.summable.sum_add_tsum_nat_add 2
  rw [hg.tsum_eq] at hh
  have hs := (summable_nat_add_iff (f := g) 2).mpr hg.summable
  have he : (fun k => g (k+2)) = major := by ext; simp [g,major]
  rw [he] at hs hh
  apply hs.hasSum_iff.mpr
  simp [g,Finset.sum_range_succ] at hh
  linarith

private theorem term_four (k : ℕ) (t : ℝ) :
    ‖term (k+2) (4+t*I)‖ ≤ (1/4)*major k := by
  rw [term_norm (by omega)]
  have hx : (2:ℝ) ≤ k+2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  simp only [add_re,re_ofNat,mul_re,ofReal_re,I_re,mul_zero,ofReal_im,I_im,zero_mul,sub_zero,add_zero]
  norm_num [Real.rpow_neg (by positivity : 0 ≤ ((k+2:ℕ):ℝ)), major]
  field_simp
  nlinarith [sq_nonneg ((k:ℝ)+2), mul_nonneg (sq_nonneg ((k:ℝ)+2)) (show 0 ≤ ((k:ℝ)+2)^2-4 by nlinarith)]

private theorem major_budget : (1/4)*(Real.pi^2/6-1) ≤ 1/5 := by
  nlinarith [mul_self_lt_mul_self Real.pi_pos.le Real.pi_lt_d2]

def decay (x : ℝ) := Real.exp (-(x-4)*Real.log 2)

private theorem term_decay (k : ℕ) {s : ℂ} (hs : 4 ≤ s.re) :
    ‖term (k+2) s‖ ≤ (decay s.re*(1/4))*major k := by
  let n := k+2
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < k+2 by omega)
  have lg := Real.log_le_log (by norm_num : (0:ℝ)<2) (show (2:ℝ) ≤ n by exact_mod_cast (show 2 ≤ k+2 by omega))
  have eq : ‖term n s‖ = Real.exp (-(s.re-4)*Real.log n) * ‖term n (4+(0:ℝ)*I)‖ := by
    simp only [term_norm (show 0 < n by dsimp [n]; omega), Real.rpow_def_of_pos hn]
    rw [← Real.exp_add]
    congr 1
    norm_num; ring
  rw [show k+2 = n by rfl,eq]
  change _ ≤ (decay _*(1/4))*major k
  rw [mul_assoc]
  apply mul_le_mul _ (term_four k 0) (norm_nonneg _) (Real.exp_nonneg _)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left lg (by linarith))

private theorem mollifier_tail (X : ℕ) {s : ℂ} (hs : 4 ≤ s.re) : ‖mollifier X s-1‖ ≤ decay s.re*(1/5) := by
  simp only [mollifier,add_sub_cancel_left]
  apply (norm_sum_le _ _).trans
  apply le_trans (Finset.sum_le_sum (g := fun k => (decay s.re*(1/4):ℝ)*major k) ?_) _
  · intro k _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (coeff_le _)).trans (term_decay k hs)
  · exact by
      have h := major_sum.mul_left (decay s.re*(1/4))
      exact (h.summable.sum_le_tsum (Finset.range X) (fun i _ => by unfold major decay; positivity)).trans (h.tsum_eq.le.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left major_budget (Real.exp_nonneg _)))

private theorem zeta_tail {s : ℂ} (hs : 4 ≤ s.re) : ‖riemannZeta s-1‖ ≤ decay s.re*(1/5) := by
  let f (n : ℕ) : ℂ := 1/((n:ℂ)+1)^s
  have rep (k : ℕ) : f (k+1) = term (k+2) s := by
    have hn : ((k+2:ℕ):ℂ) ≠ 0 := by exact_mod_cast (show k+2 ≠ 0 by omega)
    dsimp [f,term]
    rw [show ((k+1:ℕ):ℂ)+1 = (k+2:ℕ) by push_cast; ring, cpow_def_of_ne_zero hn]
    rw [Complex.natCast_log, neg_mul, exp_neg]
    simp
  have htail : Summable (fun k => f (k+1)) := Summable.of_norm <|
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => (rep k) ▸ term_decay k hs)
      (major_sum.summable.mul_left (decay s.re*(1/4)))
  have hf := (summable_nat_add_iff (f := f) 1).mp htail
  have hζ : riemannZeta s = 1 + ∑' k, f (k+1) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by linarith)]
    change ∑' i, f i = _
    rw [← hf.sum_add_tsum_nat_add 1]; simp [f]
  change ‖riemannZeta s-1‖ ≤ _
  rw [hζ,add_sub_cancel_left]
  apply (norm_tsum_le_tsum_norm htail.norm).trans
  apply le_trans (htail.norm.tsum_le_tsum (g := fun k => (decay s.re*(1/4):ℝ)*major k) (fun k => (rep k) ▸ term_decay k hs)
    (major_sum.summable.mul_left _)) _
  rw [(major_sum.mul_left (decay s.re*(1/4))).tsum_eq]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left major_budget (Real.exp_nonneg _)

theorem detector_log_decay (X : ℕ) {s : ℂ} (hs : 4 ≤ s.re) :
    1/2 ≤ (detector (mollifier X) s).re ∧ ‖Complex.log (detector (mollifier X) s)‖ ≤ decay s.re := by
  let z := riemannZeta s
  let m := mollifier X s
  let d := decay s.re
  have hd : 0 ≤ d := Real.exp_nonneg _
  have hd1 : d ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.log_nonneg (by norm_num)))
  have hz : ‖z-1‖ ≤ d*(1/5) := zeta_tail hs
  have hm : ‖m-1‖ ≤ d*(1/5) := mollifier_tail X hs
  have hmn : ‖m‖ ≤ 6/5 := by
    have h := norm_add_le (m-1) 1
    rw [sub_add_cancel,norm_one] at h; linarith
  have hp : ‖z*m-1‖ ≤ d*(11/25) := by
    rw [show z*m-1 = (z-1)*m+(m-1) by ring]
    apply (norm_add_le ..).trans
    rw [norm_mul]; linarith [mul_le_mul hz hmn (norm_nonneg _) (by positivity : 0 ≤ d*(1/5))]
  let v := -(z*m-1)^2
  have hv : ‖v‖ ≤ d/2 := by
    change ‖-(_)‖ ≤ _
    rw [norm_neg,norm_pow,pow_two]
    nlinarith [mul_le_mul hp (show ‖z*m-1‖ ≤ 1 by linarith) (norm_nonneg _) (by positivity : 0 ≤ d*(11/25))]
  have he : detector (mollifier X) s = 1+v := by unfold detector; dsimp [z,m,v]; ring
  rw [he]
  constructor
  · rw [add_re,one_re]; linarith [(abs_le.mp (abs_re_le_norm v)).1]
  · exact (Complex.norm_log_one_add_half_le_self (by linarith : ‖v‖ ≤ 1/2)).trans (by linarith)

theorem detector_right (X : ℕ) (t : ℝ) : 1/2 ≤ (detector (mollifier X) (4+t*I)).re :=
  (detector_log_decay X (by simp)).1

theorem mollifier_conj (X : ℕ) (s : ℂ) : mollifier X (conj s) = conj (mollifier X s) := by
  unfold mollifier term
  simp [map_sum, ← Complex.exp_conj]

end Ingham

import Tail
import Mathlib.NumberTheory.LSeries.Linearity
open Complex Real Set Filter MeasureTheory
noncomputable section
namespace RMap
def wt (n : ℕ) (s : ℂ) := Complex.exp (-(Real.log (n:ℝ):ℂ)*s)
def trunc (s : ℂ) := ∑ i ∈ Finset.range 30, coeff kMinus (i+1) * wt (i+1) s
theorem split30 {s : ℂ} (hs : 1<s.re) : f kMinus s - trunc s = LSeries tail s := by
  let a : ℕ → ℂ := fun n ↦ coeff kMinus n
  let b : ℕ → ℂ := fun n ↦ if n ≤ 30 then a n else 0
  have hab : a = b+tail := by
    funext n; dsimp [a,b,tail]; split <;> simp_all
  have hb0 : ∀ n ∉ Finset.range 31, LSeries.term b s n = 0 := by
    intro n hn
    simp only [Finset.mem_range] at hn
    simp [LSeries.term,b,show ¬n≤30 by omega]
  have hb : LSeriesSummable b s := summable_of_ne_finset_zero hb0
  have ht : LSeriesSummable tail s := by
    rw [show tail = a-b by rw [hab]; abel]
    exact LSeriesSummable.sub (ZMod.LSeriesSummable_of_one_lt_re (coeff kMinus) hs) hb
  have hv : LSeries b s = trunc s := by
    rw [LSeries,tsum_eq_sum hb0, show 31 = 30+1 by rfl, Finset.sum_range_succ']
    simp only [LSeries.term_zero,add_zero,trunc]
    apply Finset.sum_congr rfl
    intro n hn
    have hn' : n+1≤30 := Finset.mem_range.mp hn
    have hx : 0 < ((n+1:ℕ):ℝ) := by positivity
    rw [LSeries.term_def₀ (show b 0 = 0 by rfl)]
    simp only [b,ite_eq_left hn',a,Nat.cast_add_one]
    have hh : ((n:ℂ)+1) = (((n+1:ℕ):ℝ):ℂ) := by push_cast; rfl
    congr 1
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Nat.succ_ne_zero n))]
    simp only [wt]
    rw [hh, ← Complex.ofReal_log hx.le]
    ring
  change ZMod.LFunction (coeff kMinus) s - _ = _
  rw [ZMod.LFunction_eq_LSeries _ hs]
  change LSeries a s - _ = _
  rw [hab,LSeries_add hb ht,hv]; abel

theorem tailBudget {s : ℂ} (hs : 9/4 ≤ s.re) (hz : ‖s‖ ≤ 10) :
    ‖f kMinus s - trunc s‖ < 1/120 := by
  have h1 : 1 < s.re := by linarith
  rw [split30 h1,tail_abel h1,norm_mul]
  let u := -(s.re+1)
  have hu : u < -1 := by dsimp [u]; linarith
  have hi := (integrableOn_Ioi_rpow_of_lt hu (by norm_num : (0:ℝ)<30)).const_mul 3
  have hb := norm_integral_le_of_norm_le hi (f := fun x : ℝ ↦ partial5 (⌊x⌋₊ : ℕ) * (x:ℂ)^(-(s+1))) (by
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (30:ℝ)))] with x hx
    have hx' : 0 < x := lt_trans (by norm_num : (0:ℝ)<30) hx
    rw [norm_mul,Complex.norm_cpow_eq_rpow_re_of_pos hx']
    simp only [Complex.neg_re,Complex.add_re,Complex.one_re]
    exact mul_le_mul_of_nonneg_right (prefix_norm _) (Real.rpow_nonneg hx'.le _))
  rw [integral_const_mul,integral_Ioi_rpow_of_lt hu (by norm_num : (0:ℝ)<30)] at hb
  have he : u+1 = -s.re := by dsimp [u]; ring
  rw [he,neg_div_neg_eq] at hb
  have hpow : (1800:ℝ) < (30:ℝ)^s.re := by
    have hquarter : (2:ℝ) < 30^(1/4:ℝ) := by
      calc
        (2:ℝ) = (2^4:ℝ)^(1/4:ℝ) := by rw [← Real.rpow_natCast_mul (by norm_num)]; norm_num
        _ < _ := Real.rpow_lt_rpow (by norm_num) (by norm_num) (by norm_num)
    calc
      (1800:ℝ) < 30^(2:ℝ)*30^(1/4:ℝ) := by norm_num at *; linarith
      _ = 30^(9/4:ℝ) := by rw [← Real.rpow_add (by norm_num)]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by norm_num) hs
  rw [Real.rpow_neg (by norm_num : (0:ℝ)≤30)] at hb
  calc
    _ ≤ 10*(3*((30:ℝ)^s.re)⁻¹/s.re) := by
      apply mul_le_mul hz _ (norm_nonneg _) (by norm_num)
      simpa [mul_div_assoc] using hb
    _ < _ := by rw [mul_div_assoc',div_lt_iff₀ (by linarith : 0 < s.re)]
                have := (inv_strictAnti₀ (by norm_num : (0:ℝ)<1800) hpow)
                norm_num at this; linarith
end RMap

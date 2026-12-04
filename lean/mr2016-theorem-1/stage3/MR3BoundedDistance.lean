import MR3Weighted

noncomputable section
set_option autoImplicit false
open Set Filter
namespace MR2016

/-- Uniform elementary bound for the actual complex dyadic polynomial (including both endpoints). -/
theorem dyadicF_trivial (X t : ℝ) (hX : 1≤X) (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) :
    ‖dyadicF X t f‖≤3 := by
  have p : 0<X := by linarith
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ n ∈ dyadicSet X, 1/X := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' : X≤(n:ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1)
      have np : 0<(n:ℝ) := p.trans_le hn'
      have nr : ‖(n:ℂ)^(1+(t:ℂ)*Complex.I)‖=(n:ℝ) := by
        rw [←Complex.ofReal_natCast,Complex.norm_cpow_eq_rpow_re_of_pos np]
        simp [Complex.add_re,Complex.mul_re]
      rw [norm_div,nr,Complex.norm_real,Real.norm_eq_abs]
      exact div_le_div₀ zero_le_one (hf n) p hn'
    _ = ((dyadicSet X).card:ℝ)/X := by simp [div_eq_mul_inv]
    _ ≤ 3 := by
      rw [div_le_iff₀ p]
      have q : (dyadicSet X).card ≤ ⌊2*X⌋₊+1 := by unfold dyadicSet; rw [Nat.card_Icc]; omega
      have qr : ((dyadicSet X).card:ℝ) ≤ (⌊2*X⌋₊:ℝ)+1 := by exact_mod_cast q
      linarith [Nat.floor_le (show 0≤2*X by positivity)]

/-- Verified portion of the corrected general bound where the pretentious distance is bounded. -/
theorem corrected_small_distance (X t T : ℝ) (x : 1≤X) (hL : 1≤Real.log X) (hT : 1≤T)
    (f : ℕ → ℝ) (hf : ∀ n, |f n|≤1) (hM : minDistance X f t T ≤ 1) :
    ‖dyadicF X t f‖ ≤ (3*Real.exp 1)*halaszFactor (Real.log X) (minDistance X f t T) T := by
  obtain ⟨v,_,eq⟩ := minDistance_attained X f t T (by linarith)
  have mp : 0 ≤ minDistance X f t T := eq ▸ primeDistance_nonneg _ _ _ (fun n _ => hf n)
  have e := Real.exp_le_exp.mpr (neg_le_neg hM)
  have fac : Real.exp (-1) ≤ halaszFactor (Real.log X) (minDistance X f t T) T := by
    unfold halaszFactor
    have o := mul_nonneg mp (Real.exp_pos (-minDistance X f t T)).le
    have z := div_nonneg (Real.log_nonneg hL) (show 0≤Real.log X by linarith)
    have a : 0≤1/T := by positivity
    linarith
  calc
    _ ≤ 3 := dyadicF_trivial X t x f hf
    _ = (3*Real.exp 1)*Real.exp (-1) := by rw [mul_assoc,←Real.exp_add]; norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left fac (by positivity)
end MR2016

import MR3Derivative

noncomputable section
set_option autoImplicit false
open Complex
namespace MR2016

/-- Local Euler factor and its logarithmically weighted coefficients before multiplication by log p. -/
def localE (v : ℕ → ℝ) (w : ℂ) := ∑' k : ℕ, (v k:ℂ)*w^k
def localD (v : ℕ → ℝ) (w : ℂ) := ∑' k : ℕ, (k:ℂ)*((v k:ℂ)*w^k)

lemma localE_summable (v : ℕ → ℝ) (hv : ∀ k, |v k|≤1) {w : ℂ} (hw : ‖w‖≤1/2) :
    Summable (fun k : ℕ => ‖(v k:ℂ)*w^k‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (summable_geometric_of_lt_one (norm_nonneg w) (by linarith : ‖w‖<1))
  intro k; rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]; exact mul_le_of_le_one_left (by positivity) (hv k)

lemma localD_summable (v : ℕ → ℝ) (hv : ∀ k, |v k|≤1) {w : ℂ} (hw : ‖w‖≤1/2) :
    Summable (fun k : ℕ => ‖(k:ℂ)*((v k:ℂ)*w^k)‖) := by
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hasSum_coe_mul_geometric_of_norm_lt_one
    (show ‖(1/2:ℝ)‖<1 by norm_num)).summable
  intro k
  simp only [norm_mul,norm_pow,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs]
  gcongr
  exact (mul_le_of_le_one_left (by positivity) (hv k)).trans (pow_le_pow_left₀ (norm_nonneg _) hw k)

private lemma localE_tail (v : ℕ → ℝ) (v0 : v 0=1) (hv : ∀ k, |v k|≤1) {w : ℂ} (hw : ‖w‖≤1/2) :
    ‖localE v w-1‖ ≤ 2*‖w‖ := by
  have e := (localE_summable v hv hw).of_norm.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one,v0,Complex.ofReal_one,pow_zero,mul_one] at e
  rw [localE,←e,add_sub_cancel_left]
  apply tsum_of_norm_bounded (show HasSum (fun k : ℕ => (1/2:ℝ)^k*‖w‖) (2*‖w‖) by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).mul_right ‖w‖ using 1; norm_num)
  intro k
  rw [norm_mul,norm_pow,pow_succ,Complex.norm_real,Real.norm_eq_abs]
  calc
    _ ≤ ‖w‖^k*‖w‖ := mul_le_of_le_one_left (by positivity) (hv _)
    _ ≤ _ := by gcongr

/-- Higher prime powers contribute a summable error, including p = 2 and possible vanishing factors. -/
theorem local_log_remainder (v : ℕ → ℝ) (v0 : v 0=1) (hv : ∀ k, |v k|≤1) {w : ℂ} (hw : ‖w‖≤1/2) :
    ‖localD v w-(v 1:ℂ)*w*localE v w‖ ≤ 8*‖w‖^2 := by
  let z := (v 1:ℂ)*w
  have e := (localD_summable v hv hw).of_norm.sum_add_tsum_nat_add 2
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,zero_mul,zero_add,
    Nat.cast_one,one_mul,pow_one] at e
  have g := (hasSum_coe_mul_geometric_of_norm_lt_one (show ‖(1/2:ℝ)‖<1 by norm_num)).add
    ((hasSum_geometric_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num : (1/2:ℝ)<1)).mul_left 2)
  have tail : ‖localD v w-z‖ ≤ 6*‖w‖^2 := by
    rw [localD,←e,show z=(v 1:ℂ)*w from rfl,add_sub_cancel_left]
    apply tsum_of_norm_bounded (show HasSum (fun k : ℕ => ((k:ℝ)+2)*(1/2:ℝ)^k*‖w‖^2) (6*‖w‖^2) by
      convert g.mul_right (‖w‖^2) using 1
      · funext k; ring
      · norm_num)
    intro k
    rw [norm_mul,Complex.norm_natCast,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,pow_add,Nat.cast_add,Nat.cast_ofNat]
    calc
      _ ≤ ((k:ℝ)+2)*(‖w‖^k*‖w‖^2) := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) (hv _)) (by positivity)
      _ ≤ ((k:ℝ)+2)*(1/2)^k*‖w‖^2 := by rw [mul_assoc]; gcongr
  have zn : ‖z‖≤‖w‖ := by simpa [z,norm_mul] using mul_le_mul_of_nonneg_right (hv 1) (norm_nonneg w)
  change ‖localD v w-z*localE v w‖≤_
  rw [show localD v w-z*localE v w=(localD v w-z)-z*(localE v w-1) by ring]
  apply (norm_sub_le ..).trans
  rw [norm_mul]
  nlinarith [mul_le_mul zn (localE_tail v v0 hv hw) (norm_nonneg _) (norm_nonneg w)]

/-- Coefficient-level finite Euler product rule, without dividing by a potentially vanishing factor. -/
theorem product_log_remainder {ι : Type*} [DecidableEq ι] (P : Finset ι) (F D A : ι → ℂ) :
    ‖(∑ p ∈ P, (∏ q ∈ P.erase p, F q)*D p) - (∏ q ∈ P, F q)*(∑ p ∈ P, A p)‖ ≤
      ∑ p ∈ P, ‖∏ q ∈ P.erase p, F q‖*‖D p-F p*A p‖ := by
  rw [Finset.mul_sum,←Finset.sum_sub_distrib]
  apply (norm_sum_le ..).trans
  refine Finset.sum_le_sum fun p hp => ?_
  rw [←Finset.prod_erase_mul P F hp,mul_assoc,←mul_sub,norm_mul]

end MR2016

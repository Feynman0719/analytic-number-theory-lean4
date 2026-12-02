import MR5Compact

noncomputable section
set_option autoImplicit false
open Filter Finset
namespace MR2016

lemma bounded_h_theorem_one (Y : ℝ) : ∃ C : ℝ, 1<C ∧ ∀ X h δ : ℝ, 2≤h → h≤X → h≤Y → 0<δ →
    ∀ f : ℕ → ℝ, (∀ n : ℕ,0<n → |f n|≤1) → ((exceptions f X h δ).card:ℝ)≤C*X*errorFactor X h δ := by
  let B := (max 2 Y)^((2400:ℝ))
  let D := (60000:ℝ)^2*B
  have p : 0< max 2 Y := by linarith [le_max_left (2:ℝ) Y]
  have bp : 0<B := Real.rpow_pos_of_pos p _
  have dp : 0<D := by dsimp [D]; positivity
  refine ⟨4*D+2,by linarith,?_⟩
  intro X h δ h2 hx hy del f hf
  have xp : 0<X := by linarith
  have l := Real.log_pos (by linarith : 1<X)
  have hp : 0<h := by linarith
  have en := errorFactor_pos h2 hx del
  by_cases high : 60000≤δ
  · rw [threshold_large h2 hx high f hf]; simp only [Finset.card_empty,Nat.cast_zero]; positivity
  have v : (1/2:ℝ)≤Real.log h := by linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) h2,Real.log_two_gt_d9]
  have root : (1/2:ℝ)≤(Real.log h)^((1:ℝ)/3) := by
    calc
      _ = (1/2:ℝ)^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ (1/2:ℝ)^((1:ℝ)/3) := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      _ ≤ _ := Real.rpow_le_rpow (by norm_num) v (by norm_num)
  have power : h^(δ/25)≤B := by
    apply (Real.rpow_le_rpow hp.le (hy.trans (le_max_right 2 Y)) (by positivity : 0≤δ/25)).trans
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [le_max_left (2:ℝ) Y]) (by linarith [lt_of_not_ge high])
  have dn := mul_le_mul (pow_le_pow_left₀ del.le (le_of_not_ge high) 2) power (Real.rpow_nonneg hp.le _) (by norm_num : (0:ℝ)≤60000^2)
  have d : 1/2≤D*errorFactor X h δ := by
    have den : 0<δ^2*h^(δ/25) := by positivity
    have b := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1/2) den dn
    have k := div_le_div_of_nonneg_right root den.le
    have comp : (1/2:ℝ)/D≤errorFactor X h δ := by
      dsimp only [errorFactor]; exact (b.trans k).trans (le_add_of_nonneg_right (by positivity))
    exact (div_le_iff₀ dp).mp comp |>.trans_eq (mul_comm ..)
  apply (exceptions_trivial f X h δ (by linarith)).trans
  nlinarith only [mul_le_mul_of_nonneg_left d xp.le,mul_nonneg xp.le en.le]

lemma empty_above_three {X h δ : ℝ} (h4 : 4≤h) (hx : h≤X) (dt : 3≤δ)
    (f : ℕ → ℝ) (hf : ∀ n : ℕ,0<n → |f n|≤1) : exceptions f X h δ=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr; intro n hn
  obtain ⟨dy,bad⟩ := Finset.mem_filter.mp hn
  have xp : 0<X := by linarith
  have np : 0<(n:ℝ) := xp.trans_le ((mem_dyadic X xp.le n).mp dy).1
  have norm (x y : ℝ) (xx : 0<x) (y4 : 4≤y) : |intervalSum f x (x+y)/y|≤3/2 := by
    have yp : 0<y := by linarith
    rw [abs_div,abs_of_pos yp,div_le_iff₀ yp]; linarith [window_sum_abs xx (by linarith : 1≤y) f hf]
  have b := norm X X xp (by linarith); rw [←two_mul] at b
  have hlog : 1≤Real.log h := by
    have k := Real.log_le_log (by norm_num : (0:ℝ)<4) h4
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at k; norm_num at k; linarith [Real.log_two_gt_d9]
  have th : 0≤20000*Real.log (Real.log h)/Real.log h := by positivity [Real.log_nonneg hlog,zero_le_one.trans hlog]
  linarith [abs_sub (intervalSum f n (n+h)/h) (intervalSum f X (2*X)/X),norm n h np h4]
end MR2016

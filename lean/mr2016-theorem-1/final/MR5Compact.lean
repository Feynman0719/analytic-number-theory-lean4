import MR5Chebyshev

noncomputable section
set_option autoImplicit false
open Finset Filter
namespace MR2016

lemma window_sum_abs {x h : ℝ} (xp : 0<x) (h1 : 1≤h) (f : ℕ → ℝ) (hf : ∀ n : ℕ, 0<n → |f n|≤1) :
    |intervalSum f x (x+h)|≤h+1 := by
  apply (Finset.abs_sum_le_sum_abs ..).trans
  have b := Finset.sum_le_sum (s := window x h) (g := fun _ => (1:ℝ)) (fun n hn => hf n
    (Nat.cast_pos.mp (xp.trans_le ((Nat.le_ceil x).trans (by exact_mod_cast (Finset.mem_Icc.mp hn).1)))))
  rw [Finset.sum_const,nsmul_eq_mul,mul_one] at b
  exact b.trans (by linarith [(abs_le.mp (window_card xp.le h1)).2])

lemma threshold_large {X h δ : ℝ} (h2 : 2≤h) (hx : h≤X) (del : 60000≤δ)
    (f : ℕ → ℝ) (hf : ∀ n : ℕ, 0<n → |f n|≤1) : exceptions f X h δ=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr; intro n hn
  obtain ⟨dy,bad⟩ := Finset.mem_filter.mp hn
  have xp : 0<X := by linarith
  have np : 0<(n:ℝ) := xp.trans_le ((Nat.le_ceil X).trans (by exact_mod_cast (Finset.mem_Icc.mp dy).1))
  have ratio (x u : ℝ) (xx : 0<x) (u1 : 1≤u) : |intervalSum f x (x+u)/u|≤2 := by
    rw [abs_div,abs_of_pos (by linarith : 0<u),div_le_iff₀ (by linarith)]; linarith [window_sum_abs xx u1 f hf]
  have s := ratio n h np (by linarith)
  have l := ratio X X xp (by linarith)
  rw [←two_mul] at l
  have base := abs_sub (intervalSum f n (n+h)/h) (intervalSum f X (2*X)/X)
  have hp : (1/2:ℝ)≤Real.log h := by linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) h2,Real.log_two_gt_d9]
  have hl : -1≤Real.log (Real.log h) := by
    have b := Real.log_le_log (by norm_num : (0:ℝ)<1/2) hp
    rw [one_div,Real.log_inv] at b; linarith [Real.log_two_lt_d9]
  have t : -40000≤20000*Real.log (Real.log h)/Real.log h := by rw [le_div_iff₀ (by linarith)]; linarith
  change δ+20000*Real.log (Real.log h)/Real.log h<_ at bad
  linarith

def errorFactor (X h δ : ℝ) := (Real.log h)^((1:ℝ)/3)/(δ^2*h^(δ/25))+
    1/(δ^2*(Real.log X)^((1:ℝ)/50))

lemma errorFactor_pos {X h δ : ℝ} (h2 : 2≤h) (hx : h≤X) (dp : 0<δ) : 0<errorFactor X h δ := by
  have a := Real.log_pos (by linarith : 1<X)
  have b := Real.log_pos (by linarith : 1<h)
  have c : 0<h := by linarith
  dsimp [errorFactor]; positivity

theorem bounded_X_theorem_one (Y : ℝ) : ∃ C : ℝ, 1<C ∧ ∀ X h δ : ℝ, 2≤h → h≤X → X≤Y → 0<δ →
    ∀ f : ℕ → ℝ, (∀ n : ℕ, 0<n → |f n|≤1) → ((exceptions f X h δ).card:ℝ)≤C*X*errorFactor X h δ := by
  let D := (60000:ℝ)^2*(Real.log (max 3 Y))^((1:ℝ)/50)
  have ly := Real.log_pos (by linarith [le_max_left (3:ℝ) Y] : 1< max 3 Y)
  have dpos : 0<D := by dsimp [D]; positivity
  refine ⟨2*D+2,by linarith,?_⟩
  intro X h δ h2 hx xy dp f hf
  have xp : 0<X := by linarith
  have L := Real.log_pos (by linarith : 1<X)
  have lh := Real.log_pos (by linarith : 1<h)
  have hp : 0<h := by linarith
  have en := errorFactor_pos h2 hx dp
  by_cases high : 60000≤δ
  · rw [threshold_large h2 hx high f hf]; simp only [Finset.card_empty,Nat.cast_zero]; positivity
  have den := mul_le_mul (pow_le_pow_left₀ dp.le (le_of_not_ge high) 2)
    (Real.rpow_le_rpow L.le (Real.log_le_log xp (xy.trans (le_max_right 3 Y))) (by norm_num : (0:ℝ)≤1/50))
    (Real.rpow_nonneg L.le _) (by norm_num : (0:ℝ)≤60000^2)
  have inv : 1≤D*errorFactor X h δ := by
    dsimp [errorFactor]; rw [mul_add]
    have b : 1≤D*(1/(δ^2*(Real.log X)^((1:ℝ)/50))) := by rw [one_div,←div_eq_mul_inv,one_le_div (by positivity)]; exact den
    linarith [mul_nonneg dpos.le (show 0≤(Real.log h)^((1:ℝ)/3)/(δ^2*h^(δ/25)) by positivity)]
  apply (exceptions_trivial f X h δ (by linarith)).trans
  nlinarith only [mul_le_mul_of_nonneg_left inv xp.le,mul_nonneg xp.le en.le]
end MR2016

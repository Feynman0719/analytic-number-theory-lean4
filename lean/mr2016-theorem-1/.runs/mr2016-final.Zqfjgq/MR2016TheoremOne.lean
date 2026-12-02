import MR5ShortTheorem
import MR5LongTheorem
import MR5SmallWindow

noncomputable section
set_option autoImplicit false
open Filter
namespace MR2016

theorem theorem_1 :
    ∃ C : ℝ, 1 < C ∧ ∀ f : ℕ → ℝ,
      f 1 = 1 →
      (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → f (m * n) = f m * f n) →
      (∀ n : ℕ, 0 < n → |f n| ≤ 1) →
      ∀ X h δ : ℝ, 2 ≤ h → h ≤ X → 0 < δ →
        ((exceptions f X h δ).card : ℝ) ≤ C * X *
          ((Real.log h) ^ (1 / 3 : ℝ) / (δ ^ 2 * h ^ (δ / 25)) +
            1 / (δ ^ 2 * (Real.log X) ^ (1 / 50 : ℝ))) := by
  obtain ⟨K,H,k1,h4,S⟩ := theorem_one_short_range
  obtain ⟨Y,large⟩ := eventually_atTop.mp S
  obtain ⟨D,d1,compactX⟩ := bounded_X_theorem_one Y
  obtain ⟨B,_,compactH⟩ := bounded_h_theorem_one H
  obtain ⟨A,_,long⟩ := theorem_one_long_intervals
  let C := max 2 (max K (max D (max B A)))
  have two : 2≤C := le_max_left ..
  have kC : K≤C := (le_max_left ..).trans (le_max_right ..)
  have dC : D≤C := (le_max_left ..).trans ((le_max_right ..).trans (le_max_right ..))
  have bC : B≤C := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  have aC : A≤C := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans (le_max_right ..)))
  refine ⟨C,by linarith,?_⟩
  intro f f1 fm fb X h δ h2 hx dp
  have hf : PositiveMultiplicative f := ⟨f1,fm,fb⟩
  have xp : 0<X := by linarith
  have hp := errorFactor_pos h2 hx dp
  change _≤C*X*errorFactor X h δ
  have lift (c : ℝ) (cc : c≤C) (result : ((exceptions f X h δ).card:ℝ)≤c*X*errorFactor X h δ) :
      ((exceptions f X h δ).card:ℝ)≤C*X*errorFactor X h δ :=
    result.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right cc xp.le) hp.le)
  by_cases xy : X≤Y
  · exact lift D dC (compactX X h δ h2 hx xy dp f fb)
  by_cases small : h≤H
  · exact lift B bC (compactH X h δ h2 hx small dp f fb)
  by_cases tiny : δ≤(Real.log X)^(-(1/100):ℝ)
  · exact lift 2 two (theorem_one_small_delta f X h δ h2 hx dp tiny)
  by_cases high : 3≤δ
  · rw [empty_above_three (h4.trans (le_of_not_ge small)) hx high f fb]
    simp only [Finset.card_empty,Nat.cast_zero]; positivity
  by_cases len : X*refLength X≤h
  · have L := Real.log_pos (by linarith : 1<X)
    rw [refLength,Real.rpow_neg L.le,←div_eq_mul_inv] at len
    exact lift A aC (long f hf X h δ h2 hx dp len)
  exact lift K kC (large X (le_of_not_ge xy) h δ (le_of_not_ge small) (le_of_not_ge len) (le_of_not_ge tiny) (le_of_not_ge high) f hf)

end MR2016

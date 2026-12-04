import Spline
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.Analysis.Complex.ExponentialBounds
noncomputable section
namespace SplineGap
open Real
def X : ℝ := 2*10^18
def Gap (x : ℝ) : Prop := ∃ p : ℕ, p.Prime ∧ x < p ∧ (p : ℝ) ≤ x + c * sqrt x * log x
def FiniteData : Prop := ∀ q : ℕ, q.Prime → 11 ≤ q → (q : ℝ) ≤ X →
  ∃ p : ℕ, p.Prime ∧ q < p ∧ (p : ℝ) - q ≤ (log q)^2

private theorem log_four : 1.38 < log 4 := by
  have h := Real.log_pow (2 : ℝ) 2
  norm_num at h
  linarith [Real.log_two_gt_d9]

theorem small {x : ℝ} (hx : 4 ≤ x) (h : x < 11) : Gap x := by
  have hc : (0.85 : ℝ) ≤ c := by norm_num [c]
  have hl := log_four.le.trans (Real.log_le_log (by norm_num) hx)
  have hs : (2 : ℝ) ≤ sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have w := mul_le_mul (mul_le_mul hc hs (by norm_num) (by norm_num [c])) hl
    (by norm_num) (by positivity)
  by_cases h5 : x < 5
  · exact ⟨5, by decide, by exact_mod_cast h5, by push_cast; linarith⟩
  by_cases h7 : x < 7
  · exact ⟨7, by decide, by exact_mod_cast h7, by push_cast; linarith⟩
  have hs7 : (2.6 : ℝ) ≤ sqrt x := (Real.le_sqrt (by norm_num) (by linarith)).2 (by linarith)
  have hlog := Real.log_le_log (x := (2:ℝ)^11) (y := (7:ℝ)^4) (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hlog
  norm_num at hlog
  have hl7 := Real.log_le_log (by norm_num : (0:ℝ)<7) (le_of_not_gt h7)
  have hlx : 1.9 ≤ log x := by linarith [Real.log_two_gt_d9]
  have w7 := mul_le_mul (mul_le_mul hc hs7 (by norm_num) (by norm_num [c])) hlx
    (by norm_num) (by positivity)
  exact ⟨11, by decide, by exact_mod_cast h, by push_cast; linarith⟩

theorem finiteRange (data : FiniteData) {x : ℝ} (hx : 11 ≤ x) (hX : x ≤ X) : Gap x := by
  let q := Nat.findGreatest Nat.Prime ⌊x⌋₊
  have hn : 11 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hq : 11 ≤ q := Nat.le_findGreatest hn (by decide : Nat.Prime 11)
  have hpr : q.Prime := Nat.findGreatest_spec hn (by decide : Nat.Prime 11)
  have hqx : (q : ℝ) ≤ x := le_trans (by exact_mod_cast Nat.findGreatest_le (P := Nat.Prime) ⌊x⌋₊)
    (Nat.floor_le (by linarith))
  obtain ⟨p, hp, hqp, hd⟩ := data q hpr hq (hqx.trans hX)
  have hpx : x < (p : ℝ) := by
    by_contra! hle
    exact (not_le_of_gt hqp) (Nat.le_findGreatest (Nat.le_floor hle) hp)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have ht := Real.log_le_sub_one_of_pos (div_pos (Real.sqrt_pos.2 (by linarith : (0:ℝ)<q)) (Real.exp_pos 1))
  rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt (by positivity), Real.log_exp] at ht
  have ht' := (le_div_iff₀ (Real.exp_pos 1)).1 (show log q / 2 ≤ sqrt q / exp 1 by linarith)
  have hlog := Real.log_nonneg hq1
  have hc : (0.8:ℝ) ≤ c := by norm_num [c]
  have hscale : log q ≤ c * sqrt x := calc
    log q ≤ 0.8 * sqrt q := by nlinarith [mul_nonneg hlog (show 0 ≤ exp 1 - 2.5 by linarith [Real.exp_one_gt_d9])]
    _ ≤ c * sqrt x := mul_le_mul hc (Real.sqrt_le_sqrt hqx) (Real.sqrt_nonneg _) (by norm_num [c])
  have hw := mul_le_mul hscale (Real.log_le_log (by linarith) hqx) hlog (by positivity)
  exact ⟨p, hp, hpx, by nlinarith⟩


theorem margin {m k L : ℝ} (hm : 0.781263 ≤ m) (hm' : m ≤ 0.782)
    (hk : k ≤ 1.001) (hL : 42 ≤ L) :
    1.0808 < m * log (c*L/2) -
      (0.208162 + 0.961629 + 0.001918 + 0.000002 + 0.000001*(m+k)) := by
  let a : ℝ := 1/16
  let b : ℝ := 21*c/17 - 1
  have h₁ := le_log_one_add_of_nonneg (show 0 ≤ a by norm_num [a])
  have h₂ := le_log_one_add_of_nonneg (show 0 ≤ b by norm_num [b,c])
  have h₃ : 21*c = 2^4 * (1+a)*(1+b) := by norm_num [a,b,c]
  have h₄ := log_le_log (show 0 < 21*c by norm_num [c])
    (show 21*c ≤ c*L/2 by dsimp [c] at *; linarith)
  rw [h₃, log_mul (by positivity) (by norm_num [b,c]),
    log_mul (by norm_num) (by norm_num [a]),log_pow] at h₄
  norm_num [a,b,c] at h₁ h₂
  dsimp [a,b,c] at h₄
  norm_num at h₄
  have hlog : 2.88321 ≤ log (c*L/2) := by
    dsimp [c]; linarith [Real.log_two_gt_d9]
  have hmul := mul_le_mul hm hlog (by norm_num) (by linarith)
  linarith

def EmptyIntervalEstimate (m k : ℝ) : Prop :=
  ∀ x : ℝ, X ≤ x → ¬ Gap x → 42 ≤ log x ∧
    (c * log x / 2 - 0.000001) * k ≤
      m * (log x / 2 - log (c*log x/2) + 0.000001) +
      0.208162 + 0.961629 + 0.001918 + 0.000002

theorem transferFromBounds {m k : ℝ} (hm : 0.781263 ≤ m) (hm' : m ≤ 0.782)
    (hk : k ≤ 1.001) (hr : m ≤ c*k) (data : FiniteData)
    (analytic : RiemannHypothesis → EmptyIntervalEstimate m k)
    (rh : RiemannHypothesis) {x : ℝ} (hx : 4 ≤ x) : Gap x := by
  by_cases h : x < 11
  · exact small hx h
  by_cases hf : x ≤ X
  · exact finiteRange data (le_of_not_gt h) hf
  by_contra hn
  obtain ⟨hL,he⟩ := analytic rh x (le_of_not_ge hf) hn
  have hmarg := margin hm hm' hk hL
  have lead := mul_le_mul_of_nonneg_right hr (show 0 ≤ log x / 2 by linarith)
  linarith only [he, hmarg, lead]
end SplineGap

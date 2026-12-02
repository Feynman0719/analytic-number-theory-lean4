import Disc
import LeftGrowth
noncomputable section
set_option autoImplicit false
open Complex Metric MeromorphicOn Function Set Filter ArithmeticFunction
namespace ShortPrimes

theorem disc_log_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) {c s : ℂ} {M d : ℝ}
    (hM : 1≤M) (hc : (1:ℝ)/4≤‖F c‖)
    (hb : ∀ r ∈ ({7/4,3/2} : Finset ℝ), ∀ z ∈ sphere c r, ‖F z‖≤M)
    (hs : ‖s-c‖≤23/20) (hd : 0<d)
    (sep : ∀ p ∈ ball c (3/2), F p=0 → d≤‖s-p‖) :
    ‖logDeriv F s‖ ≤ (120+1/(Real.log (7/6)*d))*Real.log (4*M) := by
  have nz : F s≠0 := by
    intro h
    have H := sep s (by rw [mem_ball,dist_eq_norm]; linarith) h
    simp at H; linarith
  obtain ⟨Z,m,_,cnt,mem,_,_,_,_,est⟩ := Disc.entire_norm_logDeriv_sub_sum' hF hM hc
    (hb _ (by simp)) (hb _ (by simp))
  let S := ∑ p ∈ Z, (m p:ℂ)/(s-p)
  have val : ‖S‖≤Real.log (4*M)/Real.log (7/6)/d := by
    apply (norm_sum_le ..).trans
    apply le_trans _ (div_le_div_of_nonneg_right cnt hd.le)
    rw [Finset.sum_div]
    apply Finset.sum_le_sum; intro p hp
    rw [norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hd (sep p (mem p hp).1 (mem p hp).2)
  have H := norm_add_le (logDeriv F s-S) S
  rw [sub_add_cancel] at H
  exact H.trans ((add_le_add (est s hs nz) val).trans_eq (by ring))

theorem inverse_series_lower (b : ℝ) (hb : 1<b) :
    ∃ B : ℝ, 0<B ∧ ∀ s : ℂ, s.re=b → 1≤B*‖riemannZeta s‖ := by
  let a := fun n : ℕ => (moebius n:ℂ)
  let K := ∑' n, ‖LSeries.term a (b:ℂ) n‖
  have hn : 0≤K := tsum_nonneg fun _ => norm_nonneg _
  refine ⟨K+1,by linarith,?_⟩
  intro s hs
  have h : 1<s.re := hs ▸ hb
  have H := LSeries_one_mul_Lseries_moebius h
  rw [LSeries_one_eq_riemannZeta h] at H
  have S : Summable (LSeries.term a s) := LSeriesSummable_moebius_iff.mpr h
  have bd : ‖LSeries a s‖≤K := (norm_tsum_le_tsum_norm S.norm).trans_eq
    (tsum_congr fun n => by simp [LSeries.norm_term_eq,hs])
  have eq : ‖riemannZeta s‖ * ‖LSeries a s‖ = 1 := by
    convert congrArg norm H using 1 <;> simp [a]
  nlinarith [norm_nonneg (riemannZeta s),mul_le_mul_of_nonneg_left bd (norm_nonneg (riemannZeta s))]

theorem disc_zeta_growth {z : ℂ} (h : 1/40≤z.re) :
    ‖riemannZeta₁ z‖ ≤ 42*(1+‖z‖)^2 := by
  have hp : 0<z.re := by linarith
  have rem := ClassicalZFR.mellin_bound hp
  have rb : ‖ClassicalZFR.remainder z‖≤40 := rem.trans ((div_le_iff₀ hp).mpr (by linarith))
  rw [ClassicalZFR.entireFormula hp,norm_mul]
  apply (mul_le_mul_of_nonneg_left (norm_sub_le ..) (norm_nonneg _)).trans
  rw [norm_one,norm_mul]
  have bz : ‖z-1‖≤‖z‖+1 := by simpa using norm_sub_le z 1
  have p := mul_le_mul bz rb (norm_nonneg _) (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left p (norm_nonneg z), norm_nonneg z,sq_nonneg ‖z‖]
end ShortPrimes

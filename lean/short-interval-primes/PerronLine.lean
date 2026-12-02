import FinitePerron
import VerticalSeries

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Complex MeasureTheory Filter ArithmeticFunction Salt.MR
open scoped Topology BigOperators
namespace ShortPrimes

def lineIntegral (x y c U : ℝ) : ℂ :=
  I * ∫ t in -U..U, -(weight x y ((c:ℂ)+(t:ℂ)*I))*logDeriv riemannZeta ((c:ℂ)+(t:ℂ)*I)

theorem perron_line_series {x y c : ℝ} (hx : 0<x) (hy : 0<y) (hc : 1<c) (U : ℝ) :
    HasSum (fun n : ℕ => (vonMangoldt n : ℂ) *
      (perronContour (y/n) c U - perronContour (x/n) c U)) (lineIntegral x y c U) := by
  apply ((vertical_series hx hy hc U).mul_left I).congr_fun
  intro n
  by_cases hn : n=0
  · subst n; simp
  have npos : 0<(n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  let s := fun t : ℝ => (c:ℂ)+(t:ℂ)*I
  have sc : Continuous s := by dsimp [s]; fun_prop
  have sn (t : ℝ) : s t≠0 := fun h => by have H := congrArg re h; simp [s] at H; linarith
  have pk_cont {b : ℝ} (hb : 0<b) : Continuous (fun t => pk (b/n) (s t)) :=
    ((continuous_const_cpow' (by exact_mod_cast (div_pos hb npos).ne')).comp sc).div sc sn
  have eq (t : ℝ) : weight x y (s t)*LSeries.term (fun k : ℕ => (vonMangoldt k : ℂ)) (s t) n =
      (vonMangoldt n : ℂ)*(pk (y/n) (s t)-pk (x/n) (s t)) := by
    rw [LSeries.term_of_ne_zero hn]
    simp only [weight,pk,ofReal_div]
    rw [div_cpow_ofReal_nonneg hy.le npos.le, div_cpow_ofReal_nonneg hx.le npos.le, ofReal_natCast]
    ring
  symm
  change I*(∫ t in -U..U, weight x y (s t)*LSeries.term (fun k : ℕ => (vonMangoldt k : ℂ)) (s t) n) = _
  rw [intervalIntegral.integral_congr (fun t _ => eq t)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub ((pk_cont hy).intervalIntegrable ..) ((pk_cont hx).intervalIntegrable ..)]
  unfold perronContour
  dsimp [s]
  ring

theorem verticalApprox_limit (x y : ℝ) {c : ℝ} (hc : 1<c) (U : ℝ) :
    Tendsto (fun N => verticalApprox y c U N-verticalApprox x c U N) atTop
      (𝓝 (lineIntegral (midpoint x) (midpoint y) c U)) := by
  have H := (perron_line_series (x := midpoint x) (y := midpoint y)
    (by unfold midpoint; positivity) (by unfold midpoint; positivity) hc U).tendsto_sum_nat
  apply (H.comp (tendsto_add_atTop_nat 1)).congr'
  filter_upwards with N
  rw [Function.comp_apply,verticalApprox,verticalApprox,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  rw [Nat.range_succ_eq_Icc_zero, ← Finset.add_sum_Ioc_eq_sum_Icc (Nat.zero_le N)]
  simp

end ShortPrimes

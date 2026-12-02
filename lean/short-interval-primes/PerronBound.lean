import PerronLine
noncomputable section
set_option autoImplicit false
open Complex MeasureTheory Filter ArithmeticFunction
open scoped Topology BigOperators
namespace ShortPrimes

def errorTerm (x c : ℝ) (n : ℕ) : ℝ :=
  vonMangoldt n * (2*(midpoint x/n)^c / |Real.log (midpoint x/n)|)

theorem error_summable (x : ℝ) {c : ℝ} (hc : 1<c) : Summable (errorTerm x c) := by
  let a := fun n : ℕ => (vonMangoldt n : ℂ)
  have base : Summable (LSeries.term a (c:ℂ)) := LSeriesSummable_vonMangoldt (by simpa)
  apply (base.norm.mul_left (2*(midpoint x)^c)).of_norm_bounded_eventually_nat
  have hm : 0 < midpoint x := by unfold midpoint; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (midpoint x*Real.exp 1)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hn' : midpoint x*Real.exp 1 < n := hN.trans_le (by exact_mod_cast hn)
  have npos : 0<(n:ℝ) := lt_trans (by positivity) hn'
  have nz : n≠0 := by exact_mod_cast npos.ne'
  have logbound : 1 ≤ |Real.log (midpoint x/n)| := by
    have e : Real.exp 1 < n/midpoint x := (lt_div_iff₀ hm).2 (by linarith)
    have H := Real.log_lt_log (Real.exp_pos _) e
    rw [Real.log_exp,Real.log_div npos.ne' hm.ne'] at H
    rw [Real.log_div hm.ne' npos.ne',abs_of_neg (by linarith)]
    linarith
  have nonneg : 0≤errorTerm x c n := by unfold errorTerm; positivity
  rw [Real.norm_eq_abs,abs_of_nonneg nonneg,LSeries.norm_term_eq]
  simp only [nz,ite_false,a,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg vonMangoldt_nonneg,ofReal_re]
  unfold errorTerm
  rw [Real.div_rpow hm.le npos.le]
  calc _ ≤ vonMangoldt n * (2*(midpoint x^c/(n:ℝ)^c)) := by
          exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) logbound) vonMangoldt_nonneg
       _ = _ := by ring

/-- Truncated Perron line with a convergent explicit error series for all real
endpoints. No contour displacement or unproved error estimate enters. -/
theorem truncated_perron_line (x y : ℝ) {c U : ℝ} (hc : 1<c) (hU : 0<U) :
    ‖lineIntegral (midpoint x) (midpoint y) c U -
      (2*(Real.pi:ℂ)*I)*((Chebyshev.psi y:ℂ)-Chebyshev.psi x)‖ ≤
      ((∑' n, errorTerm y c n)+(∑' n, errorTerm x c n))/U := by
  have bound (z : ℝ) (N : ℕ) : truncError z c U N ≤ (∑' n, errorTerm z c n)/U := by
    rw [le_div_iff₀ hU,truncError,Finset.sum_mul]
    apply le_trans _ ((error_summable z hc).sum_le_tsum (Finset.Ioc 0 N)
      (fun n _ => by unfold errorTerm midpoint; positivity))
    apply Finset.sum_le_sum
    intro n _
    unfold errorTerm
    rw [div_mul_eq_div_div_swap, mul_assoc, mul_assoc,
      div_mul_cancel₀ _ hU.ne']
    exact le_of_eq (by ring)
  apply le_of_tendsto ((verticalApprox_limit x y hc U).sub tendsto_const_nhds).norm
  filter_upwards [eventually_ge_atTop ⌊x⌋₊,eventually_ge_atTop ⌊y⌋₊] with N hx hy
  rw [add_div]
  exact (finite_interval_perron x y (by linarith : 0<c) hU hx hy).trans
    (add_le_add (bound y N) (bound x N))
end ShortPrimes

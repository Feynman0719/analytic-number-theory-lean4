import Perron
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.MeasureTheory.Integral.DominatedConvergence

noncomputable section
set_option autoImplicit false
open Complex MeasureTheory Filter ArithmeticFunction Set
open scoped Topology
namespace ShortPrimes

/-- On the initial Perron line the actual logarithmic derivative can be
integrated termwise, for the simultaneous two-endpoint weight. -/
theorem vertical_series {x y c : ℝ} (hx : 0<x) (hy : 0<y) (hc : 1<c) (U : ℝ) :
    let s := fun t : ℝ => (c:ℂ)+(t:ℂ)*I
    let a := fun n : ℕ => (vonMangoldt n : ℂ)
    HasSum (fun n => ∫ t in -U..U, weight x y (s t)*LSeries.term a (s t) n)
      (∫ t in -U..U, -(weight x y (s t))*logDeriv riemannZeta (s t)) := by
  intro s a
  have re (t : ℝ) : (s t).re=c := by simp [s]
  have sn (t : ℝ) : s t≠0 := fun eq => by have := re t; rw [eq,zero_re] at this; linarith
  have sc : Continuous s := by dsimp [s]; fun_prop
  have W : Continuous (fun t => weight x y (s t)) :=
    (((continuous_const_cpow' (by exact_mod_cast hy.ne')).comp sc).sub
      ((continuous_const_cpow' (by exact_mod_cast hx.ne')).comp sc)).div sc sn
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn (s := Set.uIcc (-U) U) W.continuousOn
  have base : Summable (LSeries.term a (c:ℂ)) := LSeriesSummable_vonMangoldt (by simpa)
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n _ => B*‖LSeries.term a (c:ℂ) n‖)
  · intro n
    apply Continuous.aestronglyMeasurable
    apply W.mul
    by_cases h : n=0
    · subst n; simp only [LSeries.term_zero]; exact continuous_const
    · simp only [LSeries.term_of_ne_zero h]
      exact continuous_const.div ((continuous_const_cpow' (by exact_mod_cast h)).comp sc)
        fun t => Complex.cpow_ne_zero_iff.mpr (.inl (by exact_mod_cast h))
  · intro n
    exact ae_of_all _ fun t ht => by
      rw [norm_mul]
      have same : ‖LSeries.term a (s t) n‖=‖LSeries.term a (c:ℂ) n‖ := by
        simp only [LSeries.norm_term_eq, re, ofReal_re]
      rw [same]
      exact mul_le_mul_of_nonneg_right (hB t ⟨ht.1.le,ht.2⟩) (norm_nonneg _)
  · exact ae_of_all _ fun _ _ => base.norm.mul_left B
  · exact intervalIntegrable_const
  · refine ae_of_all _ fun t _ => ?_
    have ht : 1<(s t).re := (re t) ▸ hc
    have H : HasSum (LSeries.term a (s t)) (LSeries a (s t)) := (LSeriesSummable_vonMangoldt ht).hasSum
    rw [show LSeries a (s t) = -deriv riemannZeta (s t)/riemannZeta (s t) from
      LSeries_vonMangoldt_eq_deriv_riemannZeta_div ht] at H
    simpa [logDeriv_apply,neg_div] using H.mul_left (weight x y (s t))

end ShortPrimes

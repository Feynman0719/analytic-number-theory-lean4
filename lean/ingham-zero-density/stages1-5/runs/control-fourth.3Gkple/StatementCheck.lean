import Mixed
noncomputable section
set_option autoImplicit false
open Complex Filter ArithmeticFunction MeasureTheory Set
open scoped Topology
namespace Stage5Check

/-- The single constant is chosen before T and the displacement. -/
theorem small_displacements : ∃ C : ℝ, 0<C ∧ ∀ T : ℝ, 2≤T →
    ∀ᶠ e in 𝓝[>] (0:ℝ), (∫ t in e..T+e, ‖riemannZeta ⟨(2:ℝ)⁻¹,t⟩‖^4) ≤
      C*T*(Real.log T)^4 := by
  obtain ⟨C,hc,H⟩ := Fourth.shifted_fourth_moment
  refine ⟨C,hc,?_⟩
  intro T hT
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with e he he'
  have eq (t : ℝ) : (⟨(2:ℝ)⁻¹,t⟩:ℂ) = (1/2:ℝ)+t*I := by simpa only [one_div,Fourth.line] using Fourth.line_eq (1/2) t
  simpa only [eq] using H T e hT (show 0<e from he).le he'.le

/-- Direct cutoff version for the ζM−1 left endpoint, using ordinary complex powers. -/
theorem paper_endpoint : ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ K : ℕ, 2≤K →
    ∀ T e : ℝ, 2≤T → 0≤e → e≤1 →
    (∫ t in e..T+e, ‖riemannZeta ((1/2:ℝ)+t*I)*
      (∑ n ∈ Finset.Icc 1 K, (moebius n:ℂ)/(n:ℂ)^((1/2:ℝ)+t*I))-1‖^(4/3:ℝ)) ≤
      4*((A*T*(Real.log T)^4)^(1/3:ℝ)*(B*(T+K)*Real.log K)^(2/3:ℝ)+T) := by
  obtain ⟨A,B,hA,hB,H⟩ := Fourth.mollified_endpoint
  refine ⟨A,B,hA,hB,?_⟩
  intro K hk T e ht he he'
  obtain ⟨X,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : K≠0)
  have eq (s : ℂ) : Ingham.mollifier X s = ∑ n ∈ Finset.Icc 1 (X+1), (moebius n:ℂ)/(n:ℂ)^s := by
    rw [Ingham.mollifier_sum]; apply Finset.sum_congr rfl; intro n hn
    have h := (Finset.mem_Icc.mp hn).1
    have hz : (n:ℂ)≠0 := by exact_mod_cast (by omega : n≠0)
    rw [Ingham.wave,Complex.cpow_def_of_ne_zero hz,Complex.natCast_log,neg_mul,Complex.exp_neg,div_eq_mul_inv]
  simpa only [Ingham.remainderK,eq,Nat.cast_succ] using H X hk T e ht he he'
end Stage5Check

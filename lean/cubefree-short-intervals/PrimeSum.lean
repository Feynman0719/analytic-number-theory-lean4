import Cubefree
namespace Cubefree
def candidates : List ℕ := (List.range 501).filter fun n =>
  decide (2 ≤ n) && (List.range 23).all (fun d => decide (d < 2 ∨ n ≤ d ∨ ¬ d ∣ n))

theorem prime_in_candidates {p : ℕ} (hp : p.Prime) (hl : p ≤ 500) : p ∈ candidates := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (by omega), ?_⟩
  apply Bool.and_eq_true_iff.mpr
  refine ⟨decide_eq_true hp.two_le, List.all_eq_true.mpr ?_⟩
  intro d _
  apply decide_eq_true
  by_cases hd : d ∣ p
  · rcases (Nat.dvd_prime hp).mp hd with h | h <;> omega
  · exact Or.inr (Or.inr hd)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem finite_prime_budget :
    (candidates.map (fun p => (10^9 + p^3-1) / p^3)).sum + 2000 < 174800000 := by decide

theorem reciprocals_telescope {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n:ℝ)+1)^3 ≤ 1/(2*(n:ℝ)^2) - 1/(2*((n:ℝ)+1)^2) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  field_simp
  nlinarith [sq_nonneg (n:ℝ)]
end Cubefree

import ZoneBounds
open Real
open scoped BigOperators
noncomputable section
namespace ShortPrimes

/-- Norm of the single-endpoint discrepancy on the complement of its own
nearest-integer window. The original cutoff convention is inherited unchanged. -/
def farTerm (u c U : ℝ) (n : ℕ) : ℝ :=
  if 1 ≤ |(n:ℝ)-u| then endpointNorm u c U n else 0

theorem far_endpoint {x T U u : ℝ} (ht : 2≤T) (htx : T≤x) (hU : T≤U)
    (hx : x≤u) (hu : u≤2*x) :
    Summable (farTerm u (1+1/log x) U) ∧
    (∑' n, farTerm u (1+1/log x) U n) ≤
      (1152+16*exp 2/log 2)*x*(log (x*T))^2/T := by
  classical
  let c := 1+1/log x
  have nonneg : 0≤farTerm u c U := by
    intro n
    unfold farTerm endpointNorm
    split_ifs <;> positivity
  have bound (S : Finset ℕ) : ∑ n ∈ S, farTerm u c U n ≤
      (1152+16*exp 2/log 2)*x*(log (x*T))^2/T := by
    let F : Finset ℕ := S.filter (fun n : ℕ => 1 ≤ |(n:ℝ)-u|)
    let mid := fun n : ℕ => u/2≤n ∧ (n:ℝ)≤2*u
    have H := inner_zone (F.filter mid) ht htx hU hx hu (by
      intro n hn
      obtain ⟨mem,lo,hi⟩ := Finset.mem_filter.mp hn
      exact ⟨lo,hi,(Finset.mem_filter.mp mem).2⟩)
    have K := outer_zone (F.filter (fun n => ¬mid n)) ht htx hU hx hu (by
      intro n hn
      obtain ⟨mem,off⟩ := Finset.mem_filter.mp hn
      exact ⟨off,(Finset.mem_filter.mp mem).2⟩)
    simp only [farTerm,← Finset.sum_filter]
    change ∑ n ∈ F, endpointNorm u c U n ≤ _
    rw [← Finset.sum_filter_add_sum_filter_not F mid]
    calc _ ≤ _ := add_le_add H K
         _ = _ := by ring
  exact ⟨summable_of_sum_le nonneg bound,Real.tsum_le_of_sum_le nonneg bound⟩

/-- A single absolute constant for both endpoints and their common height.
The series is already absolutely summed; the normalization by 2πi can be
applied afterwards. -/
theorem far_two_endpoints : ∃ C : ℝ, 0<C ∧ ∀ x h T U : ℝ,
    2≤T → T≤x → 0<h → h≤x → T≤U → U≤2*T →
    let c := 1+1/log x
    Summable (farTerm x c U) ∧ Summable (farTerm (x+h) c U) ∧
      (∑' n, farTerm x c U n) + (∑' n, farTerm (x+h) c U n) ≤
        C*x*(log (x*T))^2/T := by
  refine ⟨2*(1152+16*exp 2/log 2),by positivity,?_⟩
  intro x h T U ht htx hh hx hU _
  obtain ⟨A,B⟩ := far_endpoint ht htx hU (u := x) le_rfl (by linarith)
  obtain ⟨D,E⟩ := far_endpoint ht htx hU (u := x+h) (by linarith) (by linarith)
  exact ⟨A,D,(add_le_add B E).trans_eq (by ring)⟩
end ShortPrimes

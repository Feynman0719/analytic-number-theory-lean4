import EndpointKernel
noncomputable section
set_option autoImplicit false
open Complex ArithmeticFunction Salt.MR
open scoped BigOperators
namespace ShortPrimes

/-- The entire part of the real-endpoint error coming from |n-x|<1.
The bound includes n=x when the endpoint is an integer. -/
theorem nearest_terms {x c U : ℝ} (hx : 2≤x) (hc : 1≤c) (hc' : c≤3)
    (hU : 0≤U) (cap : U≤2*x) (S : Finset ℕ)
    (close : ∀ n∈S, |(n:ℝ)-x|<1) :
    ∑ n ∈ S, ‖scale*cutoffTerm x n-(vonMangoldt n:ℂ)*perronContour (x/n) c U‖ ≤
      2*Real.log (2*x)*(‖scale‖+32*Real.log (1+2*x)) := by
  classical
  have floors := (Nat.floor_eq_iff (by linarith : 0≤x)).mp (Eq.refl ⌊x⌋₊)
  have sub : S ⊆ {⌊x⌋₊,⌊x⌋₊+1} := by
    intro n hn
    have near := abs_lt.mp (close n hn)
    have a : (⌊x⌋₊:ℝ)<(n:ℝ)+1 := by linarith
    have b : (n:ℝ)<(⌊x⌋₊:ℝ)+2 := by linarith
    have a' : ⌊x⌋₊<n+1 := by exact_mod_cast a
    have b' : n<⌊x⌋₊+2 := by exact_mod_cast b
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have card : S.card ≤ 2 := (Finset.card_le_card sub).trans (Finset.card_le_two)
  have L : 0≤Real.log (2*x) := Real.log_nonneg (by linarith)
  have K : 0≤Real.log (1+2*x) := Real.log_nonneg (by linarith)
  calc _ ≤ ∑ _n ∈ S, Real.log (2*x)*(‖scale‖+32*Real.log (1+2*x)) := by
        apply Finset.sum_le_sum; intro n hn
        have near := abs_lt.mp (close n hn)
        have np : 0<(n:ℝ) := by linarith
        have nn : 0<n := by exact_mod_cast np
        apply (endpoint_term_bound (by linarith : 0<x) hc hU nn).trans
        have pow : (x/n)^c ≤ 8 := calc
          _ ≤ (2:ℝ)^c := Real.rpow_le_rpow (by positivity) ((div_le_iff₀ np).2 (by linarith)) (by linarith)
          _ ≤ (2:ℝ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc'
          _ = 8 := by norm_num
        have l := (vonMangoldt_le_log (n := n)).trans (Real.log_le_log np (by linarith : (n:ℝ)≤2*x))
        apply mul_le_mul l _ (by have := Real.log_nonneg (show 1≤1+U by linarith); positivity) L
        apply add_le_add le_rfl
        have inc := Real.log_le_log (by linarith : 0<1+U) (by linarith : 1+U≤1+2*x)
        exact mul_le_mul (by linarith) inc (Real.log_nonneg (by linarith)) (by norm_num)
       _ ≤ _ := by
         simp only [Finset.sum_const,nsmul_eq_mul]
         rw [mul_assoc (2:ℝ)]
         apply mul_le_mul_of_nonneg_right (by exact_mod_cast card)
         positivity
end ShortPrimes

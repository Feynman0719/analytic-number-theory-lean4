import EndpointWindow
import Mathlib.NumberTheory.Harmonic.Bounds
noncomputable section
open Real ArithmeticFunction Set
open scoped BigOperators
namespace ShortPrimes

/-- A uniform estimate over arbitrary finite subsets, including both Dirichlet tails. -/
theorem dirichlet_mass (S : Finset ℕ) {e : ℝ} (he : 0<e) :
    ∑ n ∈ S, vonMangoldt n / (n:ℝ)^(1+2*e) ≤ 1/e^2 := by
  let f := fun t : ℝ => t^(-1-e)
  let N := S.sup id + 2
  have mono : AntitoneOn f (Icc 1 (N:ℝ)) := fun a ha b _ hab =>
    Real.rpow_le_rpow_of_nonpos (by linarith [ha.1]) hab (by linarith)
  have hN : 1≤N := by dsimp [N]; omega
  have sum := mono.sum_le_integral_Ico hN
  have int : (∫ t in (1:ℝ)..N, f t) ≤ 1/e := by
    rw [show f=(fun t : ℝ => t^(-1-e)) from rfl,integral_rpow (.inr ⟨by linarith,by
      rw [uIcc_of_le (by exact_mod_cast hN)]; simp⟩)]
    rw [show -1-e+1= -e by ring,one_rpow,div_neg,← neg_div]
    rw [div_le_div_iff_of_pos_right he]
    linarith [Real.rpow_nonneg (Nat.cast_nonneg N) (-e)]
  let A := S.filter (2≤·)
  have eq : ∑ n ∈ S, vonMangoldt n / (n:ℝ)^(1+2*e) =
      ∑ n ∈ A, vonMangoldt n / (n:ℝ)^(1+2*e) := by
    symm
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro n hn h
    have : ¬2≤n := fun hh => h (Finset.mem_filter.mpr ⟨hn,hh⟩)
    interval_cases n <;> simp
  rw [eq]
  calc _ ≤ ∑ n ∈ A, f ((n-1:ℕ)+1) / e := by
          apply Finset.sum_le_sum
          intro n hn
          have h := (Finset.mem_filter.mp hn).2
          have np : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
          rw [Nat.cast_sub (by omega : 1≤n),Nat.cast_one,sub_add_cancel]
          calc _ ≤ (((n:ℝ)^e/e)/(n:ℝ)^(1+2*e)) := by
                     gcongr; exact vonMangoldt_le_log.trans (log_le_rpow_div np.le he)
               _ = _ := by
                     dsimp [f]
                     rw [show -1-e=e-(1+2*e) by ring,Real.rpow_sub np]; ring
       _ = (∑ k ∈ A.image (fun n : ℕ => (n-1:ℕ)), f ((k:ℝ)+1))/e := by
          rw [Finset.sum_div,Finset.sum_image]; intro i hi j hj h
          change i-1=j-1 at h
          have := (Finset.mem_filter.mp hi).2
          have := (Finset.mem_filter.mp hj).2
          omega
       _ ≤ (∑ k ∈ Finset.Ico 1 N, f ((k:ℝ)+1))/e := by
          apply div_le_div_of_nonneg_right _ he.le
          apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun k _ _ => Real.rpow_nonneg (by positivity) _)
          intro k hk; obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hk
          obtain ⟨hS,hn⟩ := Finset.mem_filter.mp hn
          have H : n≤S.sup id := Finset.le_sup (f := id) hS
          apply Finset.mem_Ico.mpr; dsimp [N]; omega
       _ ≤ (1/e)/e := by gcongr; exact (by simpa using sum : (∑ k ∈ Finset.Ico 1 N, f ((k:ℝ)+1)) ≤ ∫ t in (1:ℝ)..N, f t).trans int
       _ = _ := by ring
end ShortPrimes

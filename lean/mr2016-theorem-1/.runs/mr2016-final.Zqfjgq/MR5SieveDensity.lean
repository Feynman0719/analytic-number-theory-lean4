import MR5Sieve

noncomputable section
set_option autoImplicit false
open Finset Set Filter
namespace MR2016

/-- Product form of the two prime estimates, uniformly in the upper endpoint. -/
theorem sieve_products : ∃ D : ℝ, 0<D ∧ ∀ᶠ l : ℝ in atTop, ∀ h : ℝ, l≤h →
    let P := primes (cutoff h) l h
    (∏ p ∈ P,(1-(p:ℝ)⁻¹))≤(1001/1000)*(l/h) ∧
    (∏ p ∈ P,(1+2/(p:ℝ)))≤D*h^2 := by
  obtain ⟨K,kn,M⟩ := mertens_all_intervals
  obtain ⟨B,bound⟩ := prime_mass_upper
  refine ⟨Real.exp (2*B),Real.exp_pos _,?_⟩
  have logpos := Real.log_pos (by norm_num : (1:ℝ)<1001/1000)
  filter_upwards [M,eventually_ge_atTop (2:ℝ),eventually_ge_atTop (K/Real.log (1001/1000))] with l m l2 big
  intro h lh P
  have lp : 0<l := by linarith
  have hp := lp.trans_le lh
  have pr {p : ℕ} (m : p∈P) := (Finset.mem_filter.mp m).2.1
  have small : K/l≤Real.log (1001/1000) := (div_le_iff₀ lp).mpr (by linarith [(div_le_iff₀ logpos).mp big])
  have incl : P ⊆ primes (cutoff h) 0 h := by
    intro p hm; obtain ⟨n,q,a,b⟩ := Finset.mem_filter.mp hm; exact Finset.mem_filter.mpr ⟨n,q,lp.trans a,b⟩
  have upper : (∑ p ∈ P,(p:ℝ)⁻¹)≤Real.log h+B := (Finset.sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => by positivity)).trans (bound h (by linarith))
  constructor
  · calc
      _ ≤ ∏ p ∈ P,Real.exp (-(p:ℝ)⁻¹) := Finset.prod_le_prod₀ (fun p ph => sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (pr ph).pos))) (fun p _ => by linarith [Real.add_one_le_exp (-(p:ℝ)⁻¹)])
      _ = Real.exp (-(∑ p ∈ P,(p:ℝ)⁻¹)) := by rw [←Real.exp_sum,Finset.sum_neg_distrib]
      _ ≤ Real.exp (Real.log (1001/1000)-Real.log (h/l)) := Real.exp_le_exp.mpr (by have := m h lh; change _≤∑ p ∈ P,_ at this; linarith)
      _ = _ := by rw [Real.exp_sub,Real.exp_log (by norm_num : (0:ℝ)<1001/1000),Real.exp_log (div_pos hp lp)]; field_simp
  · apply (Real.prod_one_add_le_exp_sum P (fun p => by positivity : ∀ p : ℕ, 0≤2/(p:ℝ))).trans
    have e : (∑ p ∈ P,2/(p:ℝ))=2*∑ p ∈ P,(p:ℝ)⁻¹ := by simp [div_eq_mul_inv,Finset.mul_sum]
    rw [e,show h^2=Real.exp (2*Real.log h) by rw [show (2:ℝ)*Real.log h= ((2:ℕ):ℝ)*Real.log h by norm_num,Real.exp_nat_mul,Real.exp_log hp]]
    rw [←Real.exp_add]; apply Real.exp_le_exp.mpr; linarith
end MR2016

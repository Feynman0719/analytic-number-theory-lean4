import MR5Chebyshev
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Squarefree

noncomputable section
set_option autoImplicit false
open Finset
namespace MR2016

def smallSubsets (P : Finset ℕ) (k : ℕ) := P.powerset.filter (fun S => S.card≤k)

private lemma grouped_signs (P : Finset ℕ) (k : ℕ) :
    (∑ S ∈ smallSubsets P k,(-1:ℝ)^S.card)=∑ i ∈ range (k+1),(-1:ℝ)^i*(P.card.choose i:ℝ) := by
  classical
  let D := smallSubsets P k
  have part := Finset.sum_fiberwise_of_maps_to (s := D) (t := range (k+1)) (g := Finset.card)
    (f := fun S : Finset ℕ => (-1:ℝ)^S.card) (fun S h => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp h).2))
  refine part.symm.trans (Finset.sum_congr rfl ?_)
  intro i hi
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have eq : D.filter (fun s => s.card=i)=P.powersetCard i := by ext u; simp [D,smallSubsets,Finset.mem_powersetCard]; omega
  rw [eq]
  calc
    _ = ∑ _s ∈ P.powersetCard i,(-1:ℝ)^i := Finset.sum_congr rfl fun s hs => by rw [(Finset.mem_powersetCard.mp hs).2]
    _ = _ := by simp [mul_comm]

lemma brun_pointwise (P : Finset ℕ) (k n : ℕ) (np : 0<n) (prime : ∀ p ∈ P,p.Prime) :
    (if ∀ p ∈ P, ¬p∣n then (1:ℝ) else 0) ≤ ∑ S ∈ smallSubsets P (2*k),
      if (∏ p ∈ S,p)∣n then (-1:ℝ)^S.card else 0 := by
  classical
  let D := P.filter (·∣n)
  have eq : (smallSubsets P (2*k)).filter (fun S => (∏ p ∈ S,p)∣n)=smallSubsets D (2*k) := by
    ext S
    simp only [smallSubsets,Finset.mem_filter,Finset.mem_powerset]
    constructor
    · rintro ⟨⟨sub,c⟩,dv⟩
      exact ⟨fun p hp => Finset.mem_filter.mpr ⟨sub hp,dvd_trans (Finset.dvd_prod_of_mem id hp) dv⟩,c⟩
    · rintro ⟨sub,c⟩
      have pr := fun p (hp : p∈S) => prime p (Finset.mem_filter.mp (sub hp)).1
      have incl : S⊆n.primeFactors := fun p hp => Nat.mem_primeFactors.mpr ⟨pr p hp,(Finset.mem_filter.mp (sub hp)).2,np.ne'⟩
      exact ⟨⟨fun p hp => (Finset.mem_filter.mp (sub hp)).1,c⟩, (Finset.prod_dvd_prod_of_subset S n.primeFactors id incl).trans (Nat.prod_primeFactors_dvd n)⟩
  rw [←Finset.sum_filter,eq,grouped_signs]
  have empty : (∀ p ∈ P, ¬p∣n) ↔ D.card=0 := by simp [D,Finset.card_eq_zero,Finset.filter_eq_empty_iff]
  simp only [empty]
  cases m : D.card with
  | zero => simp only [ite_true]; rw [Finset.sum_range_succ']; simp
  | succ d =>
    simp only [Nat.succ_ne_zero,ite_false]
    have formula := Int.alternating_sum_range_choose_eq_choose (n := d) (m := 2*k)
    have realform : (∑ i ∈ range (2*k+1),(-1:ℝ)^i*((d+1).choose i:ℝ))=(-1:ℝ)^(2*k)*(d.choose (2*k):ℝ) := by exact_mod_cast formula
    rw [realform,pow_mul]; norm_num

end MR2016

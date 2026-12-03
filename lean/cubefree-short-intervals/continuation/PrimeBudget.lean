import PrimeSum
import Mathlib.Algebra.Order.Floor.Div
namespace Cubefree
open Finset
private def cost (p : ℕ) := (10^9+p^3-1)/p^3

private theorem rounded {p : ℕ} (hp : 0<p) : (1:ℝ)/(p:ℝ)^3 ≤ (cost p:ℝ)/10^9 := by
  have H : 10^9 ≤ p^3*cost p := le_smul_ceilDiv (pow_pos hp 3)
  have H' : (10:ℝ)^9 ≤ (p:ℝ)^3*(cost p:ℝ) := by exact_mod_cast H
  have hp' : 0<(p:ℝ) := by exact_mod_cast hp
  apply (div_le_div_iff₀ (pow_pos hp' 3) (by norm_num)).2
  linarith only [H']

private theorem tail (n : ℕ) :
    (∑ i ∈ range n, (1:ℝ)/(500+(i:ℝ)+1)^3) ≤ 1/(2*500^2)-1/(2*(500+(n:ℝ))^2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have h := reciprocals_telescope (n:=500+n) (by omega)
    push_cast at h ⊢
    rw [←add_assoc] 
    linarith only [ih,h]

theorem prime_cube_budget (P : Finset ℕ) (hp : ∀ p∈P, Nat.Prime p) :
    ∑ p ∈ P, (1:ℝ)/(p:ℝ)^3 < 1748/10000 := by
  let A := P.filter fun p => p≤500
  let B := P.filter fun p => ¬p≤500
  have ha : A⊆candidates.toFinset := fun p h => List.mem_toFinset.mpr
    (prime_in_candidates (hp _ (mem_filter.mp h).1) (mem_filter.mp h).2)
  have hsmall : ∑ p ∈ A, (1:ℝ)/(p:ℝ)^3 ≤ ((candidates.map cost).sum:ℝ)/10^9 := by
    calc
      _ ≤ ∑ p ∈ A, (cost p:ℝ)/10^9 := sum_le_sum (fun p h => rounded (hp p (mem_filter.mp h).1).pos)
      _ = (∑ p ∈ A, (cost p:ℝ))/10^9 := (sum_div ..).symm
      _ ≤ (∑ p ∈ candidates.toFinset, (cost p:ℝ))/10^9 := by
        gcongr
      _ = _ := by
        have nd : candidates.Nodup := List.Nodup.filter _ List.nodup_range
        rw [←Nat.cast_sum,List.sum_toFinset _ nd]
  let N := P.sup id
  have ht : ∑ p ∈ B, (1:ℝ)/(p:ℝ)^3 ≤ ∑ i ∈ range N, 1/(500+(i:ℝ)+1)^3 := by
    let F := fun i : ℕ => (1:ℝ)/(500+(i:ℝ)+1)^3
    have H (p : ℕ) (hz : p∈B) : p-501+501=p := by have := (mem_filter.mp hz).2; omega
    have eq : ∑ p ∈ B, (1:ℝ)/(p:ℝ)^3 = ∑ i ∈ B.image (fun p => p-501), F i := by
      rw [sum_image]
      · apply sum_congr rfl
        intro p hz
        dsimp [F]
        have h : ((p-501:ℕ):ℝ)+501=p := by exact_mod_cast H p hz
        rw [show 500+((p-501:ℕ):ℝ)+1=p by linarith]
      · intro a ha b hb he
        have := H a ha
        have := H b hb
        dsimp at he
        omega
    rw [eq]
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      have hp' : p≤N := le_sup (f:=id) (mem_filter.mp hp).1
      apply mem_range.mpr
      have := H p hp
      omega
    · intro _ _ _; positivity
  have t := (ht.trans (tail N))
  have eq : ∑ p ∈ P, (1:ℝ)/(p:ℝ)^3 = (∑ p ∈ A, (1:ℝ)/(p:ℝ)^3)+(∑ p ∈ B, (1:ℝ)/(p:ℝ)^3) :=
    (sum_filter_add_sum_filter_not ..).symm
  have hh : ((candidates.map cost).sum:ℝ)+2000<174800000 := by exact_mod_cast finite_prime_budget
  rw [eq]
  linarith only [hsmall,t,hh,show 0≤(1:ℝ)/(2*(500+(N:ℝ))^2) by positivity]
end Cubefree

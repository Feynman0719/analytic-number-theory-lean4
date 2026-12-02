import MR5Level

noncomputable section
set_option autoImplicit false
open Finset Set Filter
namespace MR2016

lemma omitted_card (X : ℝ) (B : List (ℝ × ℝ)) :
    omitted X B=(((dyadicNaturals X).filter (fun n => meetsBlocks B n=false)).card:ℝ) := by
  classical
  let S := dyadicNaturals X
  change (S.card:ℝ)-(∑ n ∈ S, sift B (fun _ => 1) n)=_
  have a : (∑ n ∈ S, sift B (fun _ => 1) n)=((S.filter (fun n => meetsBlocks B n=true)).card:ℝ) := by simp [sift]
  rw [a]
  have m := Finset.card_filter_add_card_filter_not (s := S) (p := fun n => meetsBlocks B n=true)
  simp only [Bool.not_eq_true] at m
  exact sub_eq_of_eq_add' (by exact_mod_cast m.symm)

theorem omitted_by_blocks : ∃ l₀ : ℝ, 1≤l₀ ∧ ∀ᶠ X : ℝ in atTop,
    ∀ (P Q : ℕ → ℝ) (J : ℕ), (∀ j : ℕ, 1≤j → j≤J →
      0<P j ∧ P j≤Q j ∧ l₀≤Real.log (P j) ∧ Real.log (Q j)≤Real.sqrt (Real.log X)) →
    omitted X (paperBlocks J P Q) ≤
      (101/100)*X*(∑ j ∈ Finset.Icc 1 J, Real.log (P j)/Real.log (Q j)) := by
  classical
  obtain ⟨l₀,one,est⟩ := single_block_sieve
  refine ⟨l₀,one,?_⟩
  filter_upwards [est] with X est
  intro P Q J h
  let W := dyadicNaturals X
  let A := fun j => W.filter (fun n => primeCountIn (P j) (Q j) n=0)
  let I := Finset.Icc 1 J
  have sub : W.filter (fun n => meetsBlocks (paperBlocks J P Q) n=false) ⊆ I.biUnion A := by
    intro n m
    obtain ⟨hn,no⟩ := Finset.mem_filter.mp m
    have fail : ¬(∀ r ∈ paperBlocks J P Q, 0<primeCountIn r.1 r.2 n) := by
      intro all; have yes : meetsBlocks (paperBlocks J P Q) n=true := List.all_eq_true.mpr fun r hr => decide_eq_true (all r hr)
      rw [no] at yes; contradiction
    push Not at fail
    obtain ⟨r,hr,z⟩ := fail
    obtain ⟨j,jl,ju,rfl⟩ := mem_paperBlocks.mp hr
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_Icc.mpr ⟨jl,ju⟩,Finset.mem_filter.mpr ⟨hn,by simpa using z⟩⟩
  rw [omitted_card,Finset.mul_sum]
  apply (Nat.cast_le (α := ℝ)).mpr ((Finset.card_le_card sub).trans Finset.card_biUnion_le) |>.trans
  push_cast
  apply Finset.sum_le_sum; intro j hj
  obtain ⟨jl,ju⟩ := Finset.mem_Icc.mp hj
  obtain ⟨pp,pq,pl,qu⟩ := h j jl ju
  simpa only [Real.exp_log pp,Real.exp_log (pp.trans_le pq)] using est (Real.log (P j)) (Real.log (Q j)) pl (Real.log_le_log pp pq) qu

end MR2016

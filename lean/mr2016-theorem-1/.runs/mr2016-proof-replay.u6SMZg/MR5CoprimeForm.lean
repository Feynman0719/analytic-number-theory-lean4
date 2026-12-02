import MR2016TheoremOne

noncomputable section
set_option autoImplicit false
open Finset
namespace MR2016

/-- The coprime-product convention also admits the identically zero function.
The same absolute constant in Theorem 1 works in this convention. -/
theorem theorem_one_coprime_form :
    ∃ C : ℝ, 1<C ∧ ∀ f : ℕ → ℝ,
    (∀ m n : ℕ,0< m → 0<n → m.Coprime n → f (m*n)=f m*f n) →
    (∀ n : ℕ,0<n → |f n|≤1) → ∀ X h δ : ℝ, 2≤h → h≤X → 0<δ →
    ((exceptions f X h δ).card:ℝ)≤C*X*errorFactor X h δ := by
  obtain ⟨C,cp,T⟩ := theorem_1
  refine ⟨C,cp,?_⟩
  intro f fm fb X h δ h2 hx dp
  by_cases norm : f 1=1
  · exact T f norm fm fb X h δ h2 hx dp
  have xp : 0<X := by linarith
  have zero (n : ℕ) (hn : 0<n) : f n=0 := by
    have eq := fm 1 n Nat.one_pos hn (Nat.coprime_one_left n)
    rw [one_mul] at eq
    exact (mul_eq_zero.mp (show (f 1-1)*f n=0 by linarith)).resolve_left (sub_ne_zero.mpr norm)
  have sum (x y : ℝ) (xx : 0<x) : intervalSum f x y=0 := by
    apply Finset.sum_eq_zero
    intro n m; exact zero n (Nat.cast_pos.mp (xx.trans_le ((Nat.le_ceil x).trans (by exact_mod_cast (Finset.mem_Icc.mp m).1))))
  have sub : exceptions f X h δ⊆exceptions (fun _ => 1) X h δ := by
    intro n m
    obtain ⟨dy,bad⟩ := Finset.mem_filter.mp m
    have np := xp.trans_le ((mem_dyadic X xp.le n).mp dy).1
    rw [sum _ _ np,sum _ _ xp,zero_div,zero_div,sub_self,abs_zero] at bad
    exact Finset.mem_filter.mpr ⟨dy,bad.trans_le (abs_nonneg _)⟩
  apply (Nat.cast_le (α := ℝ)).mpr (Finset.card_le_card sub) |>.trans
  exact T (fun _ => 1) rfl (by simp) (by simp) X h δ h2 hx dp

end MR2016

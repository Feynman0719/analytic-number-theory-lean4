import Mathlib
namespace Cubefree
private def weighted (s n : ℕ) (B : ℝ) :=
  ∑ i ∈ Finset.range n, (B-2*((i:ℝ)+1))*(2*((i:ℝ)+1))^s

private theorem sum_zero (n : ℕ) (B : ℝ) :
    weighted 0 n B = B*n-(n:ℝ)^2-n := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    unfold weighted at ih ⊢
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

private theorem sum_one (n : ℕ) (B : ℝ) :
    weighted 1 n B = B*((n:ℝ)^2+n)-4*(n:ℝ)^3/3-2*(n:ℝ)^2-2*n/3 := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    unfold weighted at ih ⊢
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

private theorem sum_five (n : ℕ) (B : ℝ) :
    weighted 5 n B = B*(16*(n:ℝ)^6/3+16*(n:ℝ)^5+40*(n:ℝ)^4/3-8*(n:ℝ)^2/3)
      -64*(n:ℝ)^7/7-32*(n:ℝ)^6-32*(n:ℝ)^5+32*(n:ℝ)^3/3-32*n/21 := by
  induction n with
  | zero => simp [weighted]
  | succ n ih =>
    unfold weighted at ih ⊢
    rw [Finset.sum_range_succ,ih]
    push_cast
    ring

theorem even_lattice_bounds (n : ℕ) {B : ℝ} (hn : 2*(n:ℝ)≤B) :
    (∑ i ∈ Finset.range n, (B-2*((i:ℝ)+1))) ≤ B^2/4 ∧
    (∑ i ∈ Finset.range n, (B-2*((i:ℝ)+1))*(2*((i:ℝ)+1))) ≤ B^3/12+B ∧
    (∑ i ∈ Finset.range n, (B-2*((i:ℝ)+1))*(2*((i:ℝ)+1))^5) ≤ B^7/84+B^5/3 := by
  suffices weighted 0 n B ≤ B^2/4 ∧ weighted 1 n B ≤ B^3/12+B ∧ weighted 5 n B ≤ B^7/84+B^5/3 by
    simpa [weighted] using this
  rw [sum_zero,sum_one,sum_five]
  let t := B-2*(n:ℝ)
  have ht : 0≤t := sub_nonneg.mpr hn
  have he : B=2*(n:ℝ)+t := by dsimp [t]; ring
  rw [he]
  refine ⟨?_,?_,?_⟩
  · nlinarith only [sq_nonneg t,Nat.cast_nonneg (α:=ℝ) n]
  · apply sub_nonneg.mp
    have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sq_nonneg (t-1))
    nlinarith only [h,show 0≤t^3 by positivity,ht,Nat.cast_nonneg (α:=ℝ) n]
  · cases n with
    | zero => simp; positivity
    | succ n =>
      push_cast
      apply sub_nonneg.mp
      have hh : 0≤8*((n:ℝ)+1)^5*(t-1)^2 := by positivity
      apply le_trans hh
      apply sub_nonneg.mp
      ring_nf
      positivity
end Cubefree

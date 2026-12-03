import Mathlib
namespace Cubefree

private theorem telescope_step {v : ℝ} (hv : 0<v) :
    1/(v+2)^4 ≤ 1/(6*v^3)-1/(6*(v+2)^3) := by
  field_simp
  ring_nf
  apply sub_nonneg.mp
  ring_nf
  positivity

theorem reciprocal_tail (n : ℕ) {v : ℝ} (hv : 0<v) :
    ∑ i ∈ Finset.range n, 1/(v+2*((i:ℝ)+1))^4 ≤ 1/(6*v^3)-1/(6*(v+2*n)^3) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hs := telescope_step (v:=v+2*n) (by positivity)
    push_cast
    rw [show v+2*((n:ℝ)+1)=v+2*n+2 by ring]
    linarith only [ih,hs]

theorem reciprocal_from_first (n : ℕ) {A v : ℝ} (hA : 0<A) (hv : A≤v) :
    1/v^4 + ∑ i ∈ Finset.range n, 1/(v+2*((i:ℝ)+1))^4 ≤ (1/6+1/A)/A^3 := by
  have ht := reciprocal_tail n (hA.trans_le hv)
  have he₁ := one_div_le_one_div_of_le (pow_pos hA 4) (pow_le_pow_left₀ hA.le hv 4)
  have he₂ := one_div_le_one_div_of_le (show 0<6*A^3 by positivity)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA.le hv 3) (by norm_num : (0:ℝ)≤6))
  have eq : (1/6+1/A)/A^3=1/A^4+1/(6*A^3) := by field_simp; ring
  rw [eq]
  have hz := hA.trans_le hv
  linarith only [he₁,he₂,ht,show 0≤1/(6*(v+2*(n:ℝ))^3) by positivity]

private theorem initial_six : (∑ i ∈ Finset.range 6, (1:ℝ)/(2*((i:ℝ)+1))^4) + 1/(6*12^3) ≤ 677/10000 := by
  norm_num [Finset.sum_range_succ]

theorem reciprocal_even_bound (n : ℕ) :
    (∑ i ∈ Finset.range n, (1:ℝ)/(2*((i:ℝ)+1))^4) ≤ 677/10000 := by
  by_cases hn : n≤6
  · have H := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
        (f:=fun i : ℕ => (1:ℝ)/(2*((i:ℝ)+1))^4) (fun _ _ _ => by positivity)
    linarith only [H,initial_six]
  · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (by omega : 6≤n)
    rw [hk,Finset.sum_range_add]
    have H := reciprocal_tail k (v:=12) (by norm_num)
    have eq : (∑ i ∈ Finset.range k, (1:ℝ)/(2*((((6+i:ℕ):ℝ))+1))^4) =
        ∑ i ∈ Finset.range k, 1/(12+2*((i:ℝ)+1))^4 := by
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    rw [eq]
    linarith only [H,initial_six,show 0≤(1:ℝ)/(6*(12+2*(k:ℝ))^3) by positivity]
end Cubefree

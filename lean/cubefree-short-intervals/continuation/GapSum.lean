import Mathlib
namespace Cubefree

private theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (f (i+1)-f i) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ,ih]; ring

theorem weighted_gap_count (f : ℕ → ℕ) (n : ℕ) {B : ℝ} (hB : 0<B)
    (mono : ∀ i<n, f i≤f (i+1)) :
    let gap (i : ℕ) := f (i+1)-f i
    let G := (Finset.range n).image gap
    (n:ℝ) ≤ ((f n:ℝ)-f 0)/B+
      ∑ a ∈ G.filter (fun a : ℕ => (a:ℝ)<B),
        (1-(a:ℝ)/B)*((Finset.range n).filter (fun i => gap i=a)).card := by
  let gap (i : ℕ) := f (i+1)-f i
  let I := Finset.range n
  let G := I.image gap
  let w (a : ℕ) := if (a:ℝ)<B then 1-(a:ℝ)/B else 0
  have step (i : ℕ) : (1:ℝ)≤(gap i:ℝ)/B+w (gap i) := by
    dsimp [w]; split
    · linarith
    · simp only [add_zero]; apply (le_div_iff₀ hB).2; linarith
  have S := Finset.sum_le_sum (s:=I) fun i _ => step i
  rw [Finset.sum_add_distrib,←Finset.sum_div] at S
  have he : ∑ i ∈ I, (gap i:ℝ) = (f n:ℝ)-f 0 := by
    calc
      _ = ∑ i ∈ I, ((f (i+1):ℝ)-f i) := Finset.sum_congr rfl fun i hi =>
        Nat.cast_sub (mono i (Finset.mem_range.mp hi))
      _ = _ := telescope (fun i => (f i:ℝ)) n
  rw [he] at S
  have fiber : ∑ i ∈ I, w (gap i) =
      ∑ a ∈ G, w a*((I.filter (fun i => gap i=a)).card:ℝ) := by
    calc
      _ = ∑ a ∈ G, ∑ i ∈ I.filter (fun i => gap i=a), w (gap i) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem _ hi) _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        calc
          _ = ∑ _i ∈ I.filter (fun i => gap i=a), w a := Finset.sum_congr rfl fun i hi =>
            congrArg w (Finset.mem_filter.mp hi).2
          _ = _ := by simp [mul_comm]
  rw [fiber] at S
  dsimp only
  change _ ≤ _ + ∑ a ∈ G.filter _, _ * ((I.filter (fun i => gap i=a)).card:ℝ)
  rw [Finset.sum_filter]
  simpa [I,w,ite_mul] using S
end Cubefree

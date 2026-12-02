import EndpointWindow
import Mathlib.NumberTheory.Harmonic.Bounds
noncomputable section
open Real
open scoped BigOperators
namespace ShortPrimes

theorem harmonic_image (S : Finset ℕ) (g : ℕ → ℕ) {M : ℕ}
    (inj : Set.InjOn g (S : Set ℕ)) (bounds : ∀ n∈S, g n ∈ Finset.Icc 1 M) :
    ∑ n ∈ S, ((g n:ℕ):ℝ)⁻¹ ≤ harmonic M := by
  rw [← Finset.sum_image (f := fun k : ℕ => (k:ℝ)⁻¹) inj, harmonic_eq_sum_Icc,
    Rat.cast_sum]
  simp only [Rat.cast_inv,Rat.cast_natCast]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    exact bounds i hi
  · intros; positivity

theorem distance_sum (S : Finset ℕ) {u : ℝ} (hu : 2≤u)
    (zone : ∀ n∈S, (n:ℝ)≤2*u ∧ 1≤|(n:ℝ)-u|) :
    ∑ n ∈ S, |(n:ℝ)-u|⁻¹ ≤ 3*(1+log (2*u)) := by
  classical
  let m := ⌊u⌋₊
  let M := ⌊2*u⌋₊
  have hm : (m:ℝ)≤u := Nat.floor_le (by linarith)
  have hm' : u<(m:ℝ)+1 := Nat.lt_floor_add_one _
  have hM : m≤M := Nat.floor_mono (by linarith : u≤2*u)
  let A := S.filter (fun n => n ≤ m)
  let B := S.filter (fun n => ¬n≤ m)
  have left : ∑ n ∈ A, |(n:ℝ)-u|⁻¹ ≤ harmonic M := by
    apply le_trans _ (harmonic_image A (fun n => m-n) (M := M) ?_ ?_)
    · apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hs,h⟩ := Finset.mem_filter.mp hn
      have nd : (n:ℝ)≤ m := by exact_mod_cast h
      have gap := (zone n hs).2
      rw [abs_of_nonpos (by linarith)] at gap ⊢
      have lt : n< m := by
        by_contra! bad
        have eq : n=m := by omega
        rw [eq] at gap
        linarith
      rw [Nat.cast_sub h]
      exact inv_anti₀ (sub_pos.mpr (by exact_mod_cast lt)) (by linarith)
    · intro i hi j hj eq
      dsimp only at eq
      have := (Finset.mem_filter.mp hi).2
      have := (Finset.mem_filter.mp hj).2
      omega
    · intro n hn
      obtain ⟨hs,h⟩ := Finset.mem_filter.mp hn
      have gap := (zone n hs).2
      have nd : (n:ℝ)≤ m := by exact_mod_cast h
      rw [abs_of_nonpos (by linarith)] at gap
      have : n≠m := by intro eq; subst n; linarith
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have right : ∑ n ∈ B, |(n:ℝ)-u|⁻¹ ≤ 2*(harmonic M:ℝ) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (harmonic_image B (fun n => n-m) (M := M) ?_ ?_) (by norm_num : (0:ℝ)≤2))
    · rw [Finset.mul_sum]; apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hs,h⟩ := Finset.mem_filter.mp hn
      have nd : (m:ℝ)+1≤n := by exact_mod_cast (by omega : m+1≤n)
      have gap := (zone n hs).2
      rw [abs_of_nonneg (by linarith)] at gap ⊢
      rw [Nat.cast_sub (by omega : m≤n)]
      field_simp [show 0<(n:ℝ)-u by linarith,show 0<(n:ℝ)-m by linarith]
      linarith
    · intro i hi j hj eq
      dsimp only at eq
      have := (Finset.mem_filter.mp hi).2
      have := (Finset.mem_filter.mp hj).2
      omega
    · intro n hn
      obtain ⟨hs,h⟩ := Finset.mem_filter.mp hn
      have : n≤M := (Nat.le_floor (zone n hs).1)
      exact Finset.mem_Icc.mpr ⟨by omega,by omega⟩
  have eq := Finset.sum_filter_add_sum_filter_not S (fun n => n≤ m) (fun n => |(n:ℝ)-u|⁻¹)
  change (∑ n ∈ A, _) + (∑ n ∈ B, _) = _ at eq
  have cap := harmonic_floor_le_one_add_log (2*u) (by linarith)
  change (harmonic M:ℝ)≤_ at cap
  linarith
end ShortPrimes

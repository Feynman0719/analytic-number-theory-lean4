import MR4Sparse
import Mathlib.NumberTheory.Harmonic.Bounds

noncomputable section
set_option autoImplicit false
open Finset Set
namespace MR2016

private lemma half_row (S : Finset ℝ) (u : ℝ → ℝ) (T : ℝ) (tp : 0≤T)
    (range : ∀ v ∈ S, 0≤u v ∧ u v≤T)
    (sep : ∀ v ∈ S, ∀ w ∈ S, v≠w → 1≤|u v-u w|) :
    (∑ v ∈ S, 1/(1+u v))≤1+Real.log (1+T) := by
  classical
  let n := ⌊T⌋₊+1
  let key := fun v => ⌊u v⌋₊+1
  have inj : ∀ v ∈ S, ∀ w ∈ S, key v=key w → v=w := by
    intro v hv w hw eq
    by_contra ne
    have h : ⌊u v⌋₊=⌊u w⌋₊ := Nat.add_right_cancel eq
    have x1 := Nat.floor_le (range v hv).1
    have x2 := Nat.lt_floor_add_one (u v)
    have y1 := Nat.floor_le (range w hw).1
    have y2 := Nat.lt_floor_add_one (u w)
    rw [h] at x1 x2
    rcases le_abs.mp (sep v hv w hw ne) with z|z <;> linarith
  have sub : S.image key ⊆ Finset.Icc 1 n := by
    intro i hi; obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hi
    exact Finset.mem_Icc.mpr ⟨by dsimp [key]; omega,Nat.succ_le_succ (Nat.floor_le_floor (range v hv).2)⟩
  calc
    _ ≤ ∑ v ∈ S, ((key v:ℕ):ℝ)⁻¹ := by
      apply Finset.sum_le_sum; intro v hv; rw [←one_div]; apply div_le_div_of_nonneg_left zero_le_one
      · dsimp [key]; positivity
      · dsimp [key]; push_cast; linarith [Nat.floor_le (range v hv).1]
    _ = ∑ i ∈ S.image key, (i:ℝ)⁻¹ := (Finset.sum_image (f := fun i : ℕ => (i:ℝ)⁻¹) (g := key) inj).symm
    _ ≤ ∑ i ∈ Finset.Icc 1 n, (i:ℝ)⁻¹ := Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)
    _ = (_root_.harmonic n : ℝ) := by rw [harmonic_eq_sum_Icc]; push_cast; rfl
    _ ≤ 1+Real.log n := harmonic_le_one_add_log n
    _ ≤ _ := by
      apply add_le_add le_rfl (Real.log_le_log (show 0<(n:ℝ) from Nat.cast_pos.mpr (Nat.succ_pos _)) _)
      dsimp [n]; push_cast; linarith [Nat.floor_le tp]

theorem separated_harmonic_row (S : Finset ℝ) (t T : ℝ) (tp : 0≤T) (diam : ∀ v ∈ S, |t-v|≤T)
    (sep : ∀ v ∈ S, ∀ w ∈ S, v≠w → 1≤|v-w|) :
    (∑ v ∈ S, 1/(1+|t-v|)) ≤ 2*(1+Real.log (1+T)) := by
  classical
  let u := fun v => |t-v|
  let P := S.filter (fun v => v≤t)
  let Q := S.filter (fun v => ¬v≤t)
  have pos := half_row P u T tp (fun v h => ⟨abs_nonneg _,diam v (Finset.mem_filter.mp h).1⟩) (fun v hv w hw ne => by
    obtain ⟨vs,vt⟩ := Finset.mem_filter.mp hv
    obtain ⟨ws,wt⟩ := Finset.mem_filter.mp hw
    dsimp [u]; rw [abs_of_nonneg (sub_nonneg.mpr vt),abs_of_nonneg (sub_nonneg.mpr wt),show t-v-(t-w)=w-v by ring,abs_sub_comm]
    exact sep v vs w ws ne)
  have neg := half_row Q u T tp (fun v h => ⟨abs_nonneg _,diam v (Finset.mem_filter.mp h).1⟩) (fun v hv w hw ne => by
    obtain ⟨vs,vt⟩ := Finset.mem_filter.mp hv
    obtain ⟨ws,wt⟩ := Finset.mem_filter.mp hw
    dsimp [u]; rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge vt)),abs_of_neg (sub_neg.mpr (lt_of_not_ge wt)),show -(t-v)- -(t-w)=v-w by ring]
    exact sep v vs w ws ne)
  have h := add_le_add pos neg
  dsimp only [P,Q,u] at h
  rw [Finset.sum_filter_add_sum_filter_not] at h; linarith
end MR2016

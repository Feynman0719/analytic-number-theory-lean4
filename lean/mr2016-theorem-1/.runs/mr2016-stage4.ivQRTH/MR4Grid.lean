import MR4Restriction

noncomputable section
set_option autoImplicit false
open Finset Set MeasureTheory
namespace MR2016

/-- Averaging the unit-spaced translated integer grids transfers discrete
bounds to the integral, without choosing maxima on open frequency cells. -/
theorem grid_transfer (T K : ℝ) (_tp : 0≤T) (U : Set ℝ) (mu : MeasurableSet U) (sub : U⊆Set.Ioc 0 T)
    (g : ℝ → ℝ) (gc : Continuous g)
    (disc : ∀ S : Finset ℝ, (∀ t ∈ S, t∈U) → (∀ t ∈ S, ∀ v ∈ S, t≠v → 1≤|t-v|) → (∑ t ∈ S,g t)≤K) :
    (∫ t in U,g t)≤K := by
  classical
  let N := ⌈T⌉₊
  let F := U.indicator g
  have fi : Integrable F := ((gc.integrableOn_Icc.mono_set (sub.trans Set.Ioc_subset_Icc_self)).integrable_indicator mu)
  have subN : U⊆Set.Ioc 0 (N:ℝ) := sub.trans (Set.Ioc_subset_Ioc_right (Nat.le_ceil T))
  have eq : (∫ t in U,g t) = ∫ t in (0:ℝ)..(N:ℝ),F t := by
    rw [intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
    dsimp [F]; rw [integral_indicator mu,Measure.restrict_restrict mu,inter_eq_left.mpr subN]
  have shift (i : ℕ) : (∫ s in (0:ℝ)..1,F (i+s))=∫ t in (i:ℝ)..((i+1:ℕ):ℝ),F t := by
    rw [intervalIntegral.integral_comp_add_left]; push_cast; simp
  have point (s : ℝ) : (∑ i ∈ Finset.range N,F (i+s))≤K := by
    let A := (Finset.range N).filter (fun i : ℕ => (i:ℝ)+s∈U)
    let S := A.image (fun i : ℕ => (i:ℝ)+s)
    have h := disc S (fun t ht => by obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht; exact (Finset.mem_filter.mp hi).2) (fun t ht v hv ne => by
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ht; obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hv
      have neq : i≠j := fun eq => ne (by rw [eq])
      rw [show (i:ℝ)+s-(j+s)=(i:ℝ)-j by ring]
      cases lt_or_gt_of_ne neq with
      | inl l =>
        have h : (i:ℝ)+1≤(j:ℝ) := by exact_mod_cast Nat.succ_le_of_lt l
        rw [abs_of_nonpos (by linarith : (i:ℝ)-j≤0)]; linarith
      | inr l =>
        have h : (j:ℝ)+1≤(i:ℝ) := by exact_mod_cast Nat.succ_le_of_lt l
        rw [abs_of_nonneg (by linarith : 0≤(i:ℝ)-j)]; linarith)
    rw [Finset.sum_image (fun i _ j _ eq => Nat.cast_inj.mp (add_right_cancel eq : (i:ℝ)=(j:ℝ))),Finset.sum_filter] at h
    exact h
  rw [eq,←show ((0:ℕ):ℝ)=0 from rfl,←intervalIntegral.sum_integral_adjacent_intervals (a := fun i : ℕ => (i:ℝ)) (n := N) (fun _ _ => fi.intervalIntegrable)]
  simp_rw [←shift]
  have ii (i : ℕ) : IntervalIntegrable (fun s : ℝ => F (i+s)) volume 0 1 := (fi.comp_add_left (i:ℝ)).intervalIntegrable
  rw [←intervalIntegral.integral_finsetSum (s := Finset.range N) (fun i _ => ii i)]
  have ss : IntervalIntegrable (fun s : ℝ => ∑ i ∈ Finset.range N,F (i+s)) volume 0 1 := by
    rw [show (fun s : ℝ => ∑ i ∈ Finset.range N,F (i+s)) = ∑ i ∈ Finset.range N, (fun s : ℝ => F (i+s)) by ext s; simp only [Finset.sum_apply]]
    exact IntervalIntegrable.sum (Finset.range N) (fun i _ => ii i)
  apply (intervalIntegral.integral_mono_on (by norm_num : (0:ℝ)≤1) ss (intervalIntegrable_const (c := K)) (fun s _ => point s)).trans_eq
  simp
end MR2016

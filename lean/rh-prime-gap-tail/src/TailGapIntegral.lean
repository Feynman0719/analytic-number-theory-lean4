import TailSmall
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
open MeasureTheory Set Real
noncomputable section
namespace PrimeTail

def firstPiece (n : ℕ) : Set ℝ := Ioo (primeAt n : ℝ) (primeAt n+0.499*gap n)

theorem firstPiece_pos (n : ℕ) : firstPiece n ⊆ Ioi (0:ℝ) := by
  intro x hx
  exact (Nat.cast_nonneg (primeAt n)).trans_lt hx.1

theorem firstPiece_disjoint {n m : ℕ} (hnm : n≠m) : Disjoint (firstPiece n) (firstPiece m) := by
  have H {i j : ℕ} (h : i<j) : Disjoint (firstPiece i) (firstPiece j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have ht : (primeAt (i+1):ℝ) ≤ primeAt j := by
      exact_mod_cast (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone h
    have hgap := gap_nonneg i
    have hl := hx.2
    have hr := hy.1
    unfold gap at hl hgap
    linarith
  rcases lt_or_gt_of_ne hnm with h|h
  · exact H h
  · exact (H h).symm

theorem integrate_gaps (x N k : ℝ) (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioi 0)) (hn : ∀ u : ℝ, 0<u → 0≤f u)
    (hl : ∀ n ∈ indices x N, ∀ u ∈ firstPiece n, k ≤ f u) :
    0.499*k*tail x N ≤ ∫ u in Ioi 0, f u := by
  let s := indices x N
  have hI (i : ℕ) : IntegrableOn f (firstPiece i) := hf.mono_set (firstPiece_pos i)
  have hi (i : ℕ) (hi : i∈s) : 0.499*k*gap i ≤ ∫ u in firstPiece i, f u := by
    have hconst : IntegrableOn (fun _ : ℝ => k) (firstPiece i) :=
      integrableOn_const (hs := measure_Ioo_lt_top.ne)
    have le := setIntegral_mono_on hconst (hI _) measurableSet_Ioo (hl i hi)
    rw [setIntegral_const,smul_eq_mul] at le
    change volume.real (Ioo (primeAt i : ℝ) (primeAt i+0.499*gap i))*k ≤ _ at le
    rw [volume_real_Ioo_of_le (by linarith [gap_nonneg i])] at le
    linarith
  change 0.499*k*∑ i ∈ s, gap i ≤ _
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum hi).trans
  rw [← integral_biUnion_finset s (s := firstPiece) (fun _ _ => measurableSet_Ioo)
    (fun _ _ _ _ h => firstPiece_disjoint h) (fun i _ => hI i)]
  apply setIntegral_mono_set hf
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    exact hn u hu
  · apply Filter.Eventually.of_forall
    intro u hu
    obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hu
    obtain ⟨_,hh⟩ := Set.mem_iUnion.mp hi
    exact firstPiece_pos i hh

end PrimeTail

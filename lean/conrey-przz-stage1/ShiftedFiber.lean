import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Complex.Basic

namespace Conrey

def signedShift (h k : ℕ) (p : ℕ × ℕ) : ℤ :=
  (h : ℤ) * p.1 - (k : ℤ) * p.2

theorem sum_signed_fibers (h k : ℕ) (S : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℂ) :
    (∑ p ∈ S, F p) = ∑ r ∈ S.image (signedShift h k),
      ∑ p ∈ S.filter (fun p ↦ signedShift h k p = r), F p :=
  (Finset.sum_fiberwise_of_maps_to (fun _ ↦ Finset.mem_image_of_mem (signedShift h k)) F).symm

theorem zero_fiber_iff (h k : ℕ) (p : ℕ × ℕ) :
    signedShift h k p = 0 ↔ h * p.1 = k * p.2 := by
  unfold signedShift
  rw [sub_eq_zero]
  exact_mod_cast Iff.rfl

theorem sum_diagonal_off_diagonal (h k : ℕ) (S : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℂ) :
    (∑ p ∈ S, F p) = (∑ p ∈ S.filter (fun p ↦ signedShift h k p = 0), F p) +
      ∑ p ∈ S.filter (fun p ↦ signedShift h k p ≠ 0), F p :=
  (Finset.sum_filter_add_sum_filter_not S (fun p ↦ signedShift h k p = 0) F).symm

end Conrey

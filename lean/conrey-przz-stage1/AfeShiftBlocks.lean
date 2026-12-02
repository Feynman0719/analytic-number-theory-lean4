import ShiftedFiber
import TwistedDiagonal
import Mathlib.Analysis.Normed.Module.FiniteDimension

open Levinson.Young MeasureTheory

namespace Conrey

theorem branch_norm_summable (dual : Bool) (T W : ℝ) (a b : ℂ)
    (w : ℝ → ℂ) (j h k : ℕ) (big : 32 ≤ T) (win : Window T W j w)
    (hW : 0 ≤ W) (base : BaseShifts a b (1-a-b)) (sep : 0 < ‖a+b-1‖)
    (hh : 0 < h) (hk : 0 < k) :
    Summable (fun p ↦ ‖branchPair dual a b h k w p‖) :=
  (branch_exchange dual big win hW base sep hh hk).2.summable.norm

theorem branch_shift_hasSum (dual : Bool) (T W : ℝ) (a b : ℂ)
    (w : ℝ → ℂ) (j h k : ℕ) (big : 32 ≤ T) (win : Window T W j w)
    (hW : 0 ≤ W) (base : BaseShifts a b (1-a-b)) (sep : 0 < ‖a+b-1‖)
    (hh : 0 < h) (hk : 0 < k) :
    HasSum (fun r : ℤ ↦ ∑' p : ℕ × ℕ,
      if signedShift h k (p.1+1, p.2+1) = r then branchPair dual a b h k w p else 0)
      (∫ t : ℝ, branchWave dual a b h k w t) := by
  classical
  let shift := fun p : ℕ × ℕ ↦ signedShift h k (p.1+1, p.2+1)
  have hs := (branch_exchange dual big win hW base sep hh hk).2.tsum_fiberwise shift
  simpa only [tsum_subtype, Set.indicator, Set.mem_preimage, Set.mem_singleton_iff, shift] using hs

end Conrey

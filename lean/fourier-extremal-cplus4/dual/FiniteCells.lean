import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
namespace SplineGap.Dual
def checkRun (p : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | i, n+1 => p i && checkRun p (i+1) n

theorem runSound (p : ℕ → Bool) (i len : ℕ) (h : checkRun p i len=true) :
    ∀ j, i≤j → j<i+len → p j=true := by
  induction len generalizing i with
  | zero => omega
  | succ n ih =>
    simp only [checkRun,Bool.and_eq_true] at h
    intro j hlo hhi
    by_cases eq : i=j
    · simpa only [←eq] using h.1
    · exact ih (i+1) h.2 j (by omega) (by omega)

theorem joinRuns {p : ℕ → Prop} {i a b : ℕ}
    (left : ∀ j,i≤j → j<i+a → p j) (right : ∀ j,i+a≤j → j<i+a+b → p j) :
    ∀ j,i≤j → j<i+(a+b) → p j := by
  intro j lo hi
  by_cases h : j<i+a
  · exact left j lo h
  · exact right j (by omega) (by omega)
end SplineGap.Dual

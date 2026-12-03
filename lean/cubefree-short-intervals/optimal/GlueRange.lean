import CellGlue
namespace Cubefree.Compact

theorem traverse_good {i stopIdx f : ℕ} {x C : ℝ} (low : 764 ≤ i)
    (a : (edge i:ℝ) ≤ x) (b : x ≤ edge stopIdx) (s : i<stopIdx) (hc : optimal ≤ C)
    (check : traverse stopIdx f i=true) : Good C x := by
  induction f generalizing i with
  | zero =>
    simp only [traverse,decide_eq_true_eq] at check
    omega
  | succ f ih =>
    rw [traverse,ite_eq_right (Nat.not_le.mpr s),Bool.and_eq_true] at check
    let j := min stopIdx (i+stride i)
    have chk : usable i j=true := check.1
    obtain ⟨m,_,cert⟩ := List.any_eq_true.mp chk
    by_cases below : x ≤ edge j
    · exact cell_good low a below hc cert
    have nj : i ≤ j := le_min s.le (Nat.le_add_right ..)
    have js : j<stopIdx := lt_of_le_of_ne (min_le_left ..) (by intro e; rw [e] at below; exact below b)
    exact ih (low.trans nj) (le_of_lt (lt_of_not_ge below)) js check.2
def Segment (i j : ℕ) := ∀ {x C : ℝ}, (edge i:ℝ) ≤ x → x ≤ edge j → optimal ≤ C → Good C x

theorem segment_of_check {i j f : ℕ} (low : 764 ≤ i) (s : i<j) (chk : traverse j f i=true) :
    Segment i j := fun a b hc => traverse_good low a b s hc chk

theorem join {a b c : ℕ} (left : Segment a b) (right : Segment b c) : Segment a c := by
  intro x C l u hc
  by_cases t : x ≤ edge b
  · exact left l t hc
  · exact right (lt_of_not_ge t).le u hc
end Cubefree.Compact

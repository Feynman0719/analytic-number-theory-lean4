module
public import PCRoundData
public import Mathlib.Tactic.Linarith
@[expose] public section
open W10DualFixedPoint W10RGridReflection
namespace PC22

private theorem unround (A V m F D b S : ℤ)
    (hd : 0 < D) (hm : F*10^20 ≤ m*D)
    (h : b*S*10^20 < 10^8*(A*10^20+min V 0*m)) :
    b*S*D < 10^8*(A*D+min V 0*F) := by
  have hneg := mul_le_mul_of_nonpos_left hm (min_le_right V 0)
  have hmul := mul_lt_mul_of_pos_right h hd
  apply lt_of_mul_lt_mul_right (a:=(10:ℤ)^20) (by
    nlinarith only [hmul,hneg]) (by decide)

theorem ordinary_of_round (r : Nat) (h : roundCheck r = true) :
    margin 1408 64 640000000000 r atomsTree knotsTree centersTree = true := by
  unfold roundCheck at h
  simp only [decide_eq_true_eq] at h
  unfold margin
  simp only [decide_eq_true_eq, Nat.cast_ofNat,one_mul]
  exact ⟨h.1,h.2.1,h.2.2.2.1,unround _ _ _ _ _ _ _ h.1 h.2.2.1 h.2.2.2.2⟩
end PC22

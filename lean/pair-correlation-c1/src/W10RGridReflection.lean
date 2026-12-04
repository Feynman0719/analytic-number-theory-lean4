module

public import W10DualFixedPoint

@[expose] public section

namespace W10RGridReflection
open W10DualFixedPoint

/-- Binary trie indexed by the low-order bits. Leaves carry the exact integer payload. -/
inductive Tree (α : Type) where
  | leaf (x : α)
  | node (even odd : Tree α)

def Tree.lookup {α : Type} (t : Tree α) (i : Nat) : α :=
  match t with
  | .leaf x => x
  | .node e o => if i % 2 = 0 then e.lookup (i / 2) else o.lookup (i / 2)

/-- Inclusion of 0, ..., m in the checked set. -/
def checkThrough (f : Nat → Bool) : Nat → Bool
  | 0 => f 0
  | k+1 => checkThrough f k && f (k+1)

theorem checked {f : Nat → Bool} {m : Nat} (h : checkThrough f m = true) :
    ∀ i ≤ m, f i = true := by
  induction m with
  | zero =>
    intro i hi
    have he : i = 0 := by omega
    simpa only [he, checkThrough] using h
  | succ k ih =>
    simp only [checkThrough, Bool.and_eq_true] at h
    intro i hi
    by_cases hik : i ≤ k
    · exact ih h.1 i hik
    · have : i = k+1 := by omega
      subst i
      exact h.2

theorem fold_le_half {n j : Nat} (hj : j ≤ n) : foldIndex n j ≤ n/2 := by
  unfold foldIndex
  omega

def dot (n r : Nat) (w : Tree Nat) (c : Tree Int) : Nat → Int
  | 0 => 0
  | k+1 =>
    dot n r w c k + (w.lookup (foldIndex n k) : Int) *
      (c.lookup (foldIndex n ((r*k)%n)) - err)

theorem dot_eq (n r : Nat) (hn : 0 < n) (w : Tree Nat) (c : Tree Int)
    (a : Array Nat) (v : Array Int)
    (hw : ∀ i ≤ n/2, w.lookup i = a[i]!)
    (hc : ∀ i ≤ n/2, c.lookup i = v[i]!) :
    ∀ k ≤ n, dot n r w c k = dotLower n r a v k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    simp only [dot, dotLower]
    rw [ih (by omega), hw _ (fold_le_half (by omega)), hc _ (fold_le_half (Nat.le_of_lt (Nat.mod_lt _ hn)))]

def margin (n s b r : Nat) (a v : Tree Nat) (c : Tree Int) : Bool :=
  let atom := dot n r a c n
  let knot := dot n r v c n
  let den : Int := b
  let fnum := 2 * (scale-c.lookup r+err) * ((n : Int)*piDen)^2
  let fden := (s : Int) * scale * (2*(r : Int)*piFloor)^2
  decide (0 < fden ∧ 0 ≤ fnum ∧ 1*den*scale < 10^8*atom ∧
          1*den*scale*fden < 10^8*(atom*fden + min knot 0*fnum))

theorem margin_eq (n s b r : Nat) (hn : 0 < n) (hr : r ≤ n/2)
    (ta tv : Tree Nat) (tc : Tree Int)
    (a v : Array Nat) (c : Array Int)
    (ha : ∀ i ≤ n/2, ta.lookup i = a[i]!) (hv : ∀ i ≤ n/2, tv.lookup i = v[i]!)
    (hc : ∀ i ≤ n/2, tc.lookup i = c[i]!) :
    margin n s b r ta tv tc = finiteMargin n s b a v c r := by
  simp only [margin, finiteMargin, dot_eq n r hn ta tc a c ha hc n (Nat.le_refl _),
    dot_eq n r hn tv tc v c hv hc n (Nat.le_refl _), hc r hr]

end W10RGridReflection

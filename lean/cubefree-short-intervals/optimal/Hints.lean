import Cells
set_option maxRecDepth 8192
namespace Cubefree.Compact

def pairN (L U z : ℕ) := ceilQ unit L+ceilQ (400*unit*U^3) (3333*z^3)
def twoN (L U z : ℕ) :=
  let a := p₂ U z
  if 10000*U^2*unit^3≤4995*(25*a)^3*z^2 then ceilQ unit L+a else pairN L U z
def threeN (p L U z : ℕ) :=
  let v := p₃ p U z
  if 32*2500*15*U*unit^5≤(25*v)^5*16*(5000*z-329*p) then 2*ceilQ unit L+v else pairN L U z

private theorem basic (p L U z : ℕ) :
    baseScore p L U z ≤ pairN L U z ∧ baseScore p L U z ≤ twoN L U z ∧
    baseScore p L U z ≤ threeN p L U z := by
  unfold baseScore twoN threeN pairN
  dsimp only
  split_ifs <;> omega

def via (p L U z w : ℕ) :=
  if w=0 then pairN L U z else if w=1 then twoN L U z else if w=2 then threeN p L U z else
    let base := baseScore p L U z
    if 8*p≤z then
      let r := rGap p U z
      let d := dGap p z
      let iv := invCost L r d
      if iv<base ∧ (2*r)^5*(2500*15)*U<16*(5000*z-329*p)*z^5 ∧ 350*p^3*z^11≤d^3 ∧ w∈widths
      then trial p L z r d iv base w else base
    else base

private theorem decreases (p L z r d inv c w : ℕ) : trial p L z r d inv c w ≤ c := by
  unfold trial
  dsimp only
  split
  · exact min_le_left .. 
  · rfl
private theorem mono_trial (p L z r d inv w : ℕ) : Monotone (fun c => trial p L z r d inv c w) := by
  intro a b h
  unfold trial
  dsimp only
  split
  · exact min_le_min_right _ h
  · exact h
private theorem folded {f : ℕ → ℕ → ℕ} (dec : ∀ c w, f c w≤c)
    (mono : ∀ w, Monotone (f · w)) (xs : List ℕ) (c : ℕ) :
    xs.foldl f c ≤ c ∧ ∀ w∈xs, xs.foldl f c ≤ f c w := by
  induction xs generalizing c with
  | nil => simp
  | cons v xs ih =>
    obtain ⟨small,hit⟩ := ih (f c v)
    refine ⟨small.trans (dec ..),?_⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl|h
    · exact small
    · exact (hit w h).trans (mono w (dec ..))

theorem score_via (p L U z w : ℕ) : score p L U z≤via p L U z w := by
  have b := basic p L U z
  have F := folded (decreases p L z (rGap p U z) (dGap p z) (invCost L (rGap p U z) (dGap p z)))
    (mono_trial p L z (rGap p U z) (dGap p z) (invCost L (rGap p U z) (dGap p z))) widths (baseScore p L U z)
  have small : score p L U z ≤ baseScore p L U z := by
    unfold score
    dsimp only
    split
    · split
      · exact F.1
      · rfl
    · rfl
  unfold via
  split
  · exact small.trans b.1
  split
  · exact small.trans b.2.1
  split
  · exact small.trans b.2.2
  dsimp only
  split
  next eq8 =>
    split
    next yes =>
      unfold score
      simp only [ite_eq_left eq8]
      rw [ite_eq_left (show _ ∧ _ ∧ _ from ⟨yes.1,yes.2.1,yes.2.2.1⟩)]
      exact F.2 w yes.2.2.2
    next => exact small
  next => exact small

def hintCost (p L U : ℕ) : ℕ → List ℕ → ℕ
  | _,[] => 0
  | z,w::ws => via p L U z w+hintCost p L U (z+z/25) ws

theorem consume {p L U top z z' f c rest : ℕ} (ws : List ℕ)
    (he : terminal z ws.length=z') (val : hintCost p L U z ws≤c)
    (tail : gridCost p L U top f z'≤rest) :
    gridCost p L U top (ws.length+f) z ≤ c+rest := by
  have G (v : ℕ) (ls : List ℕ) : gridCost p L U top (ls.length+f) v ≤
      hintCost p L U v ls+gridCost p L U top f (terminal v ls.length) := by
    induction ls generalizing v with
    | nil => simp [hintCost,terminal]
    | cons w ws ih =>
      rw [List.length_cons,Nat.succ_add,gridCost]
      split
      next => omega
      next =>
        simp only [hintCost,terminal,Nat.add_assoc]
        exact add_le_add (score_via p L U v w) (ih _)
  exact (G z ws).trans (add_le_add val (he ▸ tail))
end Cubefree.Compact

namespace Cubefree.Compact
def costCheck (i j m total : ℕ) : Bool :=
  let k := i/4
  let p := cut i
  let L := root (edge i) 7
  let U := root (edge j) 7+1
  let z := m*p/4
  let D := 69*(z*L).log2
  let small := ceilQ (171*p*unit) 1000+ceilQ (2511*unit) L+ceilQ (113*z*unit) D+
    ceilQ (14690*z*unit) (D^2)
  decide (0<p ∧ 2*p^7≤k^7 ∧ 0<L ∧ L^7≤edge i ∧ edge j≤U^7 ∧ p≤L ∧
    4*p≤z ∧ 16384≤z*L ∧ 0<D ∧ 2^(z*L).log2≤z*L ∧ small+total≤p*unit)

theorem certify_budget {i j m total : ℕ} (ok : costCheck i j m total=true)
    (h : gridCost (cut i) (root (edge i) 7) (root (edge j) 7+1)
      (edge j+cut i*(root (edge j) 7+1)) (6*(j/4+10)) (m*cut i/4) ≤ total) :
    cell i j m=true := by
  unfold costCheck at ok
  unfold cell
  simp only [decide_eq_true_eq] at ok ⊢
  obtain ⟨a,b,c,d,e,f,g,k,l,m,n⟩ := ok
  exact ⟨a,b,c,d,e,f,g,k,l,m,(Nat.add_le_add_left h _).trans n⟩

theorem grid_finished {p L U top z f : ℕ} (done : top≤(z*L)^3) :
    gridCost p L U top (f+1) z ≤ 0 := by simp [gridCost,done]
end Cubefree.Compact

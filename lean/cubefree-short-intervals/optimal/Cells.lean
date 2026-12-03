import NatBounds
namespace Cubefree.Compact

def edge (i : ℕ) := (4+i%4)*2^(i/4-2)
def cut (i : ℕ) := root ((i/4)^7/2) 7
def gridCost (p L U top : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => (p+1)*unit
  | f+1,z =>
    if top ≤ (z*L)^3 then 0 else
    score p L U z+gridCost p L U top f (z+z/25)
def starts (i : ℕ) : List ℕ :=
  let m := min 32 (16+((i/4-211)+1)/2)
  m :: (List.range 17).map (16+·)
def cell (i j m : ℕ) : Bool :=
  let k := i/4
  let p := cut i
  let L := root (edge i) 7
  let U := root (edge j) 7+1
  let z := m*p/4
  let D := 69*(z*L).log2
  let small := ceilQ (171*p*unit) 1000+ceilQ (2511*unit) L+ceilQ (113*z*unit) D+
    ceilQ (14690*z*unit) (D^2)
  decide (0<p ∧ 2*p^7≤k^7 ∧ 0<L ∧ L^7≤edge i ∧ edge j≤U^7 ∧ p≤L ∧
    4*p≤z ∧ 16384≤z*L ∧ 0<D ∧ 2^(z*L).log2≤z*L ∧
    small+gridCost p L U (edge j+p*U) (6*(j/4+10)) z≤p*unit)
def usable (i j : ℕ) := (starts i).any (cell i j)
def stride (i : ℕ) := if i/4<265 then 1 else if i/4<280 then 4 else
  if i/4<325 then 8 else if i/4<425 then 16 else 32
def traverse (finishIndex : ℕ) : ℕ → ℕ → Bool
  | 0,i => decide (finishIndex ≤ i)
  | f+1,i => if finishIndex ≤ i then true else
    let j := min finishIndex (i+stride i)
    usable i j && traverse finishIndex f j
end Cubefree.Compact

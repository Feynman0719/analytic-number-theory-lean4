import Hints
import PickCell
open Lean Elab Command
namespace Cubefree.Compact
private def best (p L U z : ℕ) : ℕ × ℕ := Id.run do
  let mut ans := (0,pairN L U z)
  let a := twoN L U z
  if a<ans.2 then ans := (1,a)
  let b := threeN p L U z
  if b<ans.2 then ans := (2,b)
  if 8*p≤z then
    let r := rGap p U z
    let d := dGap p z
    let iv := invCost L r d
    let base := ans.2
    if iv<base ∧ (2*r)^5*(2500*15)*U<16*(5000*z-329*p)*z^5 ∧ 350*p^3*z^11≤d^3 then
      for w in widths do
        let c := trial p L z r d iv base w
        if c<ans.2 then ans := (w,c)
  return ans

/-- Select integer witnesses and emit ordinary kernel-checked proofs for each block. -/
elab "certify_cell " out:ident a:num b:num : command => do
  let i := a.getNat
  let j := b.getNat
  let some m := (starts i).find? (cell i j) | throwError "starting cutoff search failed"
  let p := cut i
  let L := root (edge i) 7
  let U := root (edge j) 7+1
  let top := edge j+p*U
  let z0 := m*p/4
  let mut z := z0
  let mut f := 6*(j/4+10)
  let mut chunks : Array (Nat × Nat × List Nat × Nat) := #[]
  while (z*L)^3 < top do
    let zStart := z
    let mut ws := #[]
    let mut charge := 0
    for _ in [:48] do
      if top≤(z*L)^3 then break
      let (w,c) := best p L U z
      ws := ws.push w
      charge := charge+c
      z := z+z/25
    if f≤ws.size then throwError "insufficient grid length"
    f := f-ws.size
    chunks := chunks.push (zStart,z,ws.toList,charge)
  let n := fun k : Nat => Syntax.mkNumLit (toString k)
  let idFor := fun k : Nat => mkIdent <| out.getId.appendAfter ("_part"++toString k)
  let mut k := chunks.size
  let mut rest := 0
  let mut id := idFor k
  elabCommand (← `(private theorem $id : gridCost $(n p) $(n L) $(n U) $(n top) $(n f) $(n z) ≤ 0 :=
    grid_finished (by decide)))
  for (zs,ze,ws,c) in chunks.reverse do
    k := k-1
    let prev := id
    id := idFor k
    let hints := ws.toArray.map n
    let hlist ← `(([$hints,*] : List ℕ))
    elabCommand (← `(private theorem $id : gridCost $(n p) $(n L) $(n U) $(n top) $(n (f+ws.length)) $(n zs) ≤ $(n (c+rest)) :=
      consume (p:=$(n p)) (L:=$(n L)) (U:=$(n U)) (top:=$(n top)) (z:=$(n zs))
        (z':=$(n ze)) (f:=$(n f)) (c:=$(n c)) (rest:=$(n rest))
        $hlist (by decide) (by decide) $prev))
    f := f+ws.length
    rest := c+rest
  elabCommand (← `(private theorem $out : usable $a $b=true :=
    List.any_eq_true.mpr ⟨$(n m), by decide, certify_budget (total:=$(n rest)) (by decide) $id⟩))
end Cubefree.Compact

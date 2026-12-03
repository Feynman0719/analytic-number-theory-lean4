import Hints
import ExtraDefs
import ExtraGlue
open Lean Elab Command
namespace Cubefree.Improved
open _root_.Cubefree.Compact
private def best (p L U z : ℕ) : ℕ × ℕ := Id.run do
  let mut ans := (0,pairN L U z)
  let a := twoN L U z
  if a<ans.2 then ans := (1,a)
  let b := threeN p L U z
  if b<ans.2 then ans := (2,b)
  if 8*p ≤ z then
    let r := rGap p U z
    let d := dGap p z
    let iv := invCost L r d
    let base := ans.2
    if iv<base ∧ (2*r)^5*(2500*15)*U<16*(5000*z-329*p)*z^5 ∧ 350*p^3*z^11 ≤ d^3 then
      for w in widths do
        let c := trial p L z r d iv base w
        if c<ans.2 then ans := (w,c)
  return ans

private def emitOne (out : Ident) (i j d t z0 : Nat) : CommandElabM Unit := do
  let p := lengthN i d t
  let L := root (X i) 7
  let U := root (X j) 7+1
  let top := X j+p*U
  let mut z := z0
  let mut f := 6*(j/32+10)
  let mut chunks : Array (Nat × Nat × List Nat × Nat) := #[]
  while (z*L)^3 < top do
    let zStart := z
    let mut ws := #[]
    let mut charge := 0
    for _ in [:64] do
      if top ≤ (z*L)^3 then break
      let (w,c) := best p L U z
      ws := ws.push w
      charge := charge+c
      z := z+z/25
    if f ≤ ws.size then throwError "insufficient grid length"
    f := f-ws.size
    chunks := chunks.push (zStart,z,ws.toList,charge)
  let n := fun k : Nat => Syntax.mkNumLit (toString k)
  let idFor := fun k : Nat => mkIdent <| out.getId.appendAfter ("_part"++toString k)
  let mut k := chunks.size
  let mut rest := 0
  let mut id := idFor k
  elabCommand (← `(private theorem $id : gridCost $(n p) $(n L) $(n U) $(n top) $(n f) $(n z)  ≤  0 :=
    grid_finished (by decide)))
  for (zs,ze,ws,c) in chunks.reverse do
    k := k-1
    let prev := id
    id := idFor k
    let hints := ws.toArray.map n
    let hlist ← `(([$hints,*] : List ℕ))
    elabCommand (← `(private theorem $id : gridCost $(n p) $(n L) $(n U) $(n top) $(n (f+ws.length)) $(n zs)  ≤  $(n (c+rest)) :=
      consume (p:=$(n p)) (L:=$(n L)) (U:=$(n U)) (top:=$(n top)) (z:=$(n zs))
        (z':=$(n ze)) (f:=$(n f)) (c:=$(n c)) (rest:=$(n rest))
        $hlist (by decide) (by decide) $prev))
    f := f+ws.length
    rest := c+rest
  elabCommand (← `(private theorem $out : goodRow $(n i) $(n j) $(n d) $(n t) :=
    row_of_grid (z:=$(n z0)) (total:=$(n rest)) (by decide) (by decide) $id))

private def tryCut (i j d t : Nat) : Option Nat := Id.run do
  let p := lengthN i d t
  let L := root (X i) 7
  let U := root (X j) 7+1
  let top := X j+p*U
  for m in [16,17,18,15,19,14,20,13,21,12] do
    let z := m*p/2
    let cost := gridCost p L U top (6*(j/32+10)) z
    if extraCheck i j d t z cost then return some z
  return none

private def blocks (out : Ident) (d t : Nat) : Nat → Nat → Nat → CommandElabM Unit
  | 0,_,_ => throwError "subdivision bound reached"
  | fuel+1,i,j => do
    if let some z := tryCut i j d t then
      emitOne out i j d t z
    else
      if j ≤ i+1 then throwError "unproved elementary cell {i} to {j}"
      let k := (i+j)/2
      let a := mkIdent <| out.getId.appendAfter "_left"
      let b := mkIdent <| out.getId.appendAfter "_right"
      blocks a d t fuel i k
      blocks b d t fuel k j
      let n := fun v : Nat => Syntax.mkNumLit (toString v)
      elabCommand (← `(private theorem $out : goodRow $(n i) $(n j) $(n d) $(n t) := extra_join $a $b))

elab "certify_extra " out:ident a:num b:num dv:num tv:num : command => do
  let id := mkIdent <| out.getId.appendAfter "_checked"
  blocks id dv.getNat tv.getNat 20 a.getNat b.getNat
  elabCommand (← `(theorem $out : goodRow $a $b $dv $tv := $id))
end Cubefree.Improved

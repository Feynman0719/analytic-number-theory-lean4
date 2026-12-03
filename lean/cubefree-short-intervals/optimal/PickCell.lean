import Cells
open Lean Elab Tactic
namespace Cubefree.Compact
elab "pick_cell " a:num b:num : tactic => do
  let i := a.getNat
  let j := b.getNat
  let some m := (starts i).find? (cell i j) | throwError "no admissible starting cutoff"
  let e := Syntax.mkNumLit (toString m)
  evalTactic (← `(tactic| exact List.any_eq_true.mpr ⟨$e, by decide, by decide⟩))

theorem advance {i j lastIdx f : ℕ} (go : i<lastIdx) (e : min lastIdx (i+stride i)=j)
    (chk : usable i j=true) (rest : traverse lastIdx f j=true) : traverse lastIdx (f+1) i=true := by
  simp only [traverse,ite_eq_right (Nat.not_le.mpr go),e,chk,Bool.true_and,rest]

theorem arrived {lastIdx f : ℕ} : traverse lastIdx f lastIdx=true := by
  cases f <;> simp [traverse]
end Cubefree.Compact

import Stage1
import Lean

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mods := #[`ShiftedFiber, `ReducedCongruence, `ProgressionPoisson, `AfeShiftBlocks]
  let mut names : Array String := #[]
  for (n, _) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if mods.contains env.allImportedModuleNames[idx.toNat]! && !isPrivateName n && !n.isInternal then
        names := names.push n.toString
  for name in names.qsort (· < ·) do
    liftIO <| IO.println name

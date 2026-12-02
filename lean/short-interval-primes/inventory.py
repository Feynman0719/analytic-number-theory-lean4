"""Extract public theorem and definition names belonging to this run from Lean."""
from pathlib import Path
import re
import subprocess
import sys

p = Path(__file__).resolve().parent
root = sys.argv[1]
modules = set()
def visit(name):
    if name in modules:
        return
    modules.add(name)
    for dep in re.findall(r"^import ([\w.]+)", (p/(name+".lean")).read_text(), re.M):
        if (p/(dep+".lean")).exists():
            visit(dep)
visit(root)

selector = "#[" + ", ".join('"' + name + '"' for name in sorted(modules)) + "]"
source = """import ROOT
import Lean
open Lean Elab Command
run_cmd do
  let env ← getEnv
  let modules : Array String := SELECTOR
  for (n, info) in env.constants.toList do
    if n.isInternalDetail then continue
    let some idx := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[idx]!
    if !modules.contains m.toString then continue
    let kind := match info with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .axiomInfo _ => "axiom"
      | .opaqueInfo _ => "opaque"
      | _ => "other"
    IO.println s!"{m} {kind} {n}"
""".replace("ROOT",root).replace("SELECTOR",selector)
(p/"Inventory.lean").write_text(source)
proc = subprocess.run(["sh","env.sh","lean","-DwarningAsError=true","Inventory.lean"],cwd=p,capture_output=True,text=True)
if proc.returncode:
    raise SystemExit(proc.stdout+proc.stderr)
rows = sorted(line.split() for line in proc.stdout.splitlines() if line)
if not rows or any(len(row) != 3 or row[0] not in modules or row[1] not in {"theorem","definition"} for row in rows):
    raise SystemExit("Unexpected declaration inventory: "+repr([r for r in rows if len(r)!=3 or r[1] not in {"definition","theorem"}]))
(p/"declarations.tsv").write_text("".join("\t".join(row)+"\n" for row in rows))
(p/"modules.txt").write_text("\n".join(sorted(modules))+"\n")
(p/"Audit.lean").write_text("import "+root+"\n" + "".join("#print axioms "+row[2]+"\n" for row in rows))

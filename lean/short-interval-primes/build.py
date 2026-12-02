"""Compile the local dependency graph of the requested Lean modules."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import re
import subprocess
import sys

base = Path(__file__).resolve().parent
deps = {}
def visit(name):
    if name in deps:
        return
    src = base / (name + ".lean")
    imports = re.findall(r"^import ([\w.]+)", src.read_text(), re.M)
    deps[name] = [m for m in imports if (base / (m + ".lean")).exists()]
    for m in deps[name]:
        visit(m)

for root in sys.argv[1:]:
    visit(root)

def compile_module(name):
    src, dest = (base / (name + ext) for ext in (".lean", ".olean"))
    if dest.exists() and dest.stat().st_mtime_ns >= max(
            p.stat().st_mtime_ns for p in [src] + [base / (m + ".olean") for m in deps[name]]):
        return True
    with (base / (name + ".build.log")).open("w") as log:
        result = subprocess.run(["sh", "env.sh", "lean", "-DwarningAsError=true",
                                 "-o", str(dest), src.name], cwd=base, stdout=log, stderr=subprocess.STDOUT)
    print(name, result.returncode, flush=True)
    return result.returncode == 0

pending, done, failed = set(deps), set(), set()
with ThreadPoolExecutor(max_workers=3) as pool:
    running = {}
    while pending or running:
        for m in sorted(pending):
            if failed.intersection(deps[m]):
                pending.remove(m)
                failed.add(m)
            elif set(deps[m]) <= done:
                pending.remove(m)
                running[pool.submit(compile_module, m)] = m
        if not running:
            if pending and not any(set(deps[m]) & failed for m in pending):
                raise RuntimeError("cycle in local imports")
            continue
        for future in wait(running, return_when=FIRST_COMPLETED).done:
            m = running.pop(future)
            (done if future.result() else failed).add(m)
sys.exit(bool(failed))

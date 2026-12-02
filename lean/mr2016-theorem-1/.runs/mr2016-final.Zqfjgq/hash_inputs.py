from pathlib import Path
import hashlib

run = Path.cwd()
modules = Path("modules.txt").read_text().splitlines()
stages = [run.parent / n for n in (
    "mr2016-stage4.ivQRTH", "mr2016-stage3.XtfJoy",
    "mr2016-stage2.9SlUDb", "mr2016-stage1.okFdnk")]
seen = set()
inputs = set()

def dependencies(src):
    if src in seen:
        return
    seen.add(src)
    for line in src.read_text().splitlines():
        if not line.startswith("import "):
            continue
        module = line.split()[1]
        for stage in [run] + stages:
            path = stage / (module + ".lean")
            if not path.is_file():
                continue
            if stage != run:
                inputs.update([path, path.with_suffix(".olean")])
            dependencies(path)
            break

def manifest(name, files):
    import os
    rows = []
    for path in sorted(set(files)):
        rel = os.path.relpath(path, run)
        rows.append(hashlib.sha256(path.read_bytes()).hexdigest() + "  " + rel)
    Path(name).write_text("\n".join(rows) + "\n")

sources = [run / (m + ".lean") for m in modules]
for source in sources:
    dependencies(source)
files = ["lean-version.txt", "roots.txt", "modules.txt", "kernel.json", "env.sh",
         "build.sh", "verify.sh", "hash_inputs.py", "check_statement.py", "theorem-kernel.json"]
manifest("SOURCE.sha256", sources + [run / s for s in files])
manifest("DEPENDENCIES.sha256", inputs)

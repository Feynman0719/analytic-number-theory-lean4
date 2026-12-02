"""Check the pinned environment, target signature, proof dependencies and independent kernel."""
from pathlib import Path
import gzip
import hashlib
import re
import shutil
import subprocess

base = Path(__file__).resolve().parent
def run(*args, output=None):
    subprocess.run(args,cwd=base,stdout=output,stderr=subprocess.STDOUT,check=True)

def capture(*args):
    return subprocess.check_output(args,cwd=base,text=True).strip()

version = capture("sh","env.sh","lean","--version")
revision = capture("git","-C","../lean-audit-v4.4ZceTa/mathlib-project/.lake/packages/mathlib","rev-parse","HEAD")
if "Lean (version 4.36.0," not in version or "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" not in version or revision!="fc4f59e577feb1a4956671bc04ac18aaaf8cd842":
    raise SystemExit("pinned environment mismatch")
(base/"lean-version.txt").write_text(version+"\n")
(base/"mathlib-commit.txt").write_text(revision+"\n")
draft = (base.parent/"control-short-primes.bt0WOv"/"TargetDraft.lean").read_text()
result = (base/"TargetDraft.lean").read_text()
def proposition(source):
    return source.split("theorem control_ingham_short_primes :",1)[1].split(":=",1)[0].strip()
if proposition(draft)!=proposition(result):
    raise SystemExit("signature differs from the fixed draft")
(base/"signature.sha256").write_text(hashlib.sha256(proposition(result).encode()).hexdigest()+"  control_ingham_short_primes signature\n")

with (base/"basis-check.log").open("w") as out:
    run("shasum","-a","256","-c","basis.sha256",output=out)
run("python3","build.py","TargetDraft")
run("python3","inventory.py","TargetDraft")
with (base/"axioms.log").open("w") as out:
    run("sh","env.sh","lean","-DwarningAsError=true","-o","Audit.olean","Audit.lean",output=out)
names = [row.split("\t")[2] for row in (base/"declarations.tsv").read_text().splitlines()]
records = re.sub(r"\n[ \t]+"," ",(base/"axioms.log").read_text()).splitlines()
allowed = {"propext","Classical.choice","Quot.sound"}
if len(names)!=len(records):
    raise SystemExit("axiom record count mismatch")
roots = {"control_ingham_short_primes","ShortPrimes.track_a","ShortPrimes.weyl_zero_density","ShortPrimes.power_region"}
if not roots.issubset(names):
    raise SystemExit("missing a main declaration")
for name, line in zip(names,records):
    if line==f"'{name}' does not depend on any axioms":
        used = set()
    else:
        pattern = re.escape("'"+name+"' depends on axioms: ")+r"\[([^\]]*)\]"
        match = re.fullmatch(pattern,line)
        if not match: raise SystemExit("invalid axiom record: "+line)
        used = set(match[1].split(", "))
    if used-allowed or (name in roots and used!=allowed):
        raise SystemExit("unexpected axioms: "+line)
inspect = ["control_ingham_short_primes","ShortPrimes.critical_growth_weyl","ShortPrimes.weyl_zero_density",
           "Salt.Vk.zeta_zero_free_region_pow","ShortPrimes.track_a_of_power_region"]
(base/"Types.lean").write_text("import TargetDraft\n"+"".join("#check @"+n+"\n" for n in inspect))
with (base/"statement-types.log").open("w") as out:
    run("sh","env.sh","lean","-DwarningAsError=true","Types.lean",output=out)
export = base/"proofs.ndjson"
with export.open("wb") as out:
    run("sh","env.sh","leanexport","Audit","--",*names,output=out)
with (base/"kernel.log").open("w") as out:
    run("sh","env.sh","nanoda_bin","kernel.json",output=out)
kernel=(base/"kernel.log").read_text()
match = re.search(r"Checked (\d+) declarations with no errors",kernel)
if not match:
    raise SystemExit("missing nanoda success record")
digest=hashlib.sha256()
with export.open("rb") as f:
    for block in iter(lambda:f.read(8*1024*1024),b""):
        digest.update(block)
(base/"export.sha256").write_text(digest.hexdigest()+"  proofs.ndjson\n")
with export.open("rb") as src, (base/"proofs.ndjson.gz").open("wb") as dest:
    with gzip.GzipFile(filename="",fileobj=dest,mode="wb",mtime=0,compresslevel=1) as gz:
        shutil.copyfileobj(src,gz,1024*1024)
export.unlink()
print(f"{len(names)} public declarations; nanoda checked {match[1]}; sha256 {digest.hexdigest()}",flush=True)

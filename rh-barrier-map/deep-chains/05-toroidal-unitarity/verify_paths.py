"""Search pinned Git tree paths, using blob-free fetches for missing local trees."""
from concurrent.futures import ThreadPoolExecutor
import subprocess
import re

repos = {
    "leanprover-community/mathlib4":"fc4f59e577feb1a4956671bc04ac18aaaf8cd842",
    "AlexKontorovich/PrimeNumberTheoremAnd":"471f10c8164d59ed782680c5cd5d884e632e43c9",
    "smccolm/Lean":"bed45b21cb18f26f4d234422ebaa8b17e6624f05",
    "jyh/salt":"03feea6366a79033d9ea69bf8942fa6c68193ec5",
    "google-deepmind/formal-conjectures":"d0fda0934a9d758a213534fe0c14936c4386f777",
    "openai/math":"3344da59991ed94f9ba711217b29c1d760badfa6",
    "leanprover/lean-eval":"073ce14baf8f79c1d92f3d54d6039db2791237c4",
}
def scan(item):
    repo, rev = item
    import tempfile
    local={
      "leanprover-community/mathlib4":"../lean-audit-v4.4ZceTa/mathlib-project/.lake/packages/mathlib",
      "smccolm/Lean":"../annals-selection.W1xinN/repos/smccolm",
      "AlexKontorovich/PrimeNumberTheoremAnd":"../annals-selection.W1xinN/repos/PNT"}
    with tempfile.TemporaryDirectory() as tmp:
        root=local.get(repo,tmp)
        if root==tmp:
            subprocess.run(["git","init","--bare","-q",tmp],check=True)
            subprocess.run(["git","-C",tmp,"fetch","-q","--filter=blob:none","--depth=1",
                            "https://github.com/"+repo+".git",rev],check=True)
        names=subprocess.check_output(["git","-C",root,"ls-tree","-r","--name-only","-z",rev]).decode().split(chr(0))
        scope="complete"
    files=[p for p in names if p.endswith(".lean")]
    pat=re.compile("toroidal|maass.?selberg|hecke.?period|zagier.?regular|cm.?equidistribution|duke.?equidistribution", re.I)
    return repo,rev,scope,len(files),[p for p in files if pat.search(p)]
with ThreadPoolExecutor(7) as pool:
    for r in pool.map(scan,repos.items()):
        print(*r,flush=True)

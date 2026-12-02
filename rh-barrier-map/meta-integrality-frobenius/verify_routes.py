"""Index the 45 named tracks; only read earlier reports, including axis 2 revisions."""
from pathlib import Path
from hashlib import sha256
ROOT=Path(__file__).resolve().parent.parent
DEEP=('jensen','kloosterman','weil-flow','eisenstein-toroidal','toroidal-unitarity',
      'prolate-spectral','adelic-sonin','modular-family-moments')
axes=[(str(i), f'rattack-axis{i}-*') for i in range(1,25)]
cross=[('C'+letter,f'rcross-{letter}-*') for letter in 'ABCDEFGHIJKL']
tracks=axes+cross+[('S34','rinverse-stage34-*')]+[(f'D{i}',f'rdeep-chain-{s}-*') for i,s in enumerate(DEEP,1)]
assert len(tracks)==len(set(x for x,_ in tracks))==45
for name,pattern in tracks:
    reports=sorted(p/'REPORT.md' for p in ROOT.glob(pattern))
    assert reports and all(p.is_file() for p in reports)
    for p in reports:
        b=p.read_bytes()
        lines=b.decode().splitlines()
        print(name, p.relative_to(ROOT),sha256(b).hexdigest(),lines[0])
        print(next(s for s in lines[1:] if s.strip())[:360])
print('45 tracks, 47 source reports (axis 2 includes v3/v4)')
assert sum(len(list(ROOT.glob(pattern))) for _,pattern in tracks)==47

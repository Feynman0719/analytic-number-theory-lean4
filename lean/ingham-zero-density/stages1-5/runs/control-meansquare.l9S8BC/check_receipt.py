"""Check that each source declaration was printed and exported to the checked kernel stream."""
import gzip
import hashlib
import json
import re
from pathlib import Path

modules = 'FiniteMean Blocks RightMean Weighted MobiusCancel Sieve Coefficients SharpMean ZetaMajor semantic/Certificate'.split()
expected = set()
for module in modules:
    namespace = 'Stage4Certificate' if module.startswith('semantic/') else 'Ingham'
    for private, name in re.findall(r'^(private )?(?:def|theorem|lemma) (\w+)\b', Path(module+'.lean').read_text(), re.M):
        prefix = '_private.'+module.replace('/', '.')+'.0.' if private else ''
        expected.add(prefix+namespace+'.'+name)

permitted = {'propext', 'Classical.choice', 'Quot.sound'}
seen_axioms = {}
for path in ['axioms.log', 'compile.log', 'semantic/certificate.log']:
    for name, values in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", Path(path).read_text()):
        seen_axioms[name] = set(values.split(', '))
assert expected == seen_axioms.keys(), (expected-seen_axioms.keys(), seen_axioms.keys()-expected)
assert all(values <= permitted for values in seen_axioms.values())
print(f'Individual axiom reports checked: {len(expected)}')
print('Individual axiom sets:', sorted({tuple(sorted(s)) for s in seen_axioms.values()}))

names = {0:''}
found = set()
digest = hashlib.sha256()
with gzip.open('proofs.ndjson.gz','rb') as stream:
    for line in stream:
        digest.update(line)
        if b'"in":' in line:
            entry = json.loads(line)
            if 'in' not in entry:
                continue
            symbol = entry.get('str', entry.get('num'))
            prefix = names[symbol['pre']]
            value = str(symbol.get('str', symbol.get('i')))
            names[entry['in']] = prefix+'.'+value if prefix else value
        elif line.startswith((b'{"thm":',b'{"def":')):
            declaration = next(iter(json.loads(line).values()))
            name = names[declaration['name']]
            if name in expected:
                found.add(name)
assert found == expected, expected-found
assert digest.hexdigest() == Path('export.sha256').read_text().split()[0]
print(f'Named declarations found in checked export: {len(found)}')
print('Uncompressed export SHA-256:', digest.hexdigest())

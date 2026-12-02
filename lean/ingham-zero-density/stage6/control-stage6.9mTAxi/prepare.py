from pathlib import Path
import hashlib
import re

modules = 'Mass Powers Interior JensenCount TotalCount Closure TargetDraft Signature'.split()
draft = Path('../control-ingham.rLK6G6/TargetDraft.lean').read_bytes()
final = Path('TargetDraft.lean').read_bytes()
header = b'theorem control_ingham_density :'
def signature(source):
    return header + source.split(header, 1)[1].split(b' := by', 1)[0]
original = signature(draft)
assert original == signature(final)
reference = Path('Signature.lean').read_bytes().split(b'theorem referenceSignature :', 1)[1].split(b' := _root_', 1)[0]
assert reference == original[len(header):]
print('Original draft SHA-256:', hashlib.sha256(draft).hexdigest())
print('Identical theorem header SHA-256:', hashlib.sha256(original).hexdigest())

decls = []
for module in modules:
    src = Path(module+'.lean').read_text()
    assert not re.search(r'\b(?:sorry|admit|axiom|native_decide)\b', src)
    assert 'set_option autoImplicit false' in src
    ns = '' if module == 'TargetDraft' else 'InghamFinish.'
    decls.extend((kind, ns+name) for kind,name in re.findall(r'^(def|theorem) (\w+)\b', src, re.M))
Path('declarations.tsv').write_text(''.join(kind+'\t'+name+'\n' for kind,name in decls))
Path('Audit.lean').write_text('import Signature\nset_option autoImplicit false\n' +
    ''.join('#print axioms '+name+'\n#check @'+name+'\n' for _,name in decls))
print('Named declarations:',len(decls))


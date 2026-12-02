"""Compare the fixed draft with the closed theorem and its interval semantics."""
from pathlib import Path
from hashlib import sha256
import re

draft = Path("../mr2016-stage1.okFdnk/TargetDraft.lean").read_text()
final = Path("MR2016TheoremOne.lean").read_text()
definitions = Path("MR5Definitions.lean").read_text()

def signature(s):
    return s.split("theorem theorem_1 :", 1)[1].split(" := by\n", 1)[0]

def definitions_of(s):
    return s.split("namespace MR2016\n", 1)[1].split("\nset_option warn.sorry", 1)[0].split("\nend MR2016", 1)[0].strip()

for label, original, actual in [
    ("Theorem 1 signature", signature(draft), signature(final)),
    ("intervalSum and exceptions definitions", definitions_of(draft), definitions_of(definitions))
]:
    assert original == actual, label
    print(f"{label} identical, SHA-256 {sha256(actual.encode()).hexdigest()}")

for name in Path("modules.txt").read_text().splitlines():
    content = Path(name + ".lean").read_text()
    assert not re.search(r'\b(sorry|admit|sorryAx)\b|^\s*axiom\s|^import TargetDraft\s*$', content, re.M), name
print("No placeholders, axiom declarations or draft imports in the final-run modules.")


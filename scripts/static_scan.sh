#!/bin/sh
set -eu

ROOT=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd -P)

python3 - "$ROOT" <<'PY'
import re, sys
from pathlib import Path

root = Path(sys.argv[1])
pat = re.compile(r"\b(axiom|sorry|admit|opaque|unsafe|partial|native_decide|implemented_by|extern|trustCompiler)\b")

def strip_lean_comments_and_strings(text: str) -> str:
    out = []
    i, n = 0, len(text)
    depth = 0
    in_str = False
    while i < n:
        if depth > 0:
            if text[i:i+2] == "/-":
                depth += 1; i += 2
            elif text[i:i+2] == "-/":
                depth -= 1; i += 2
            else:
                if text[i] == "\n": out.append("\n")
                i += 1
        elif in_str:
            if text[i] == "\\" and i + 1 < n:
                i += 2
            elif text[i] == '"':
                in_str = False; i += 1
            else:
                if text[i] == "\n": out.append("\n")
                i += 1
        else:
            if text[i:i+2] == "/-":
                depth = 1; i += 2
            elif text[i:i+2] == "--":
                while i < n and text[i] != "\n":
                    i += 1
            elif text[i] == '"':
                in_str = True; i += 1
            else:
                out.append(text[i]); i += 1
    return "".join(out)

lean_files = [root / "Statements.lean", *sorted((root / "lean").rglob("*.lean"))]
hits = []
for f in lean_files:
    cleaned = strip_lean_comments_and_strings(f.read_text(encoding="utf-8", errors="ignore"))
    for lineno, line in enumerate(cleaned.splitlines(), 1):
        # Ignore `#print axioms` commands
        if re.match(r"^\s*#print\s+axioms\b", line):
            continue
        m = pat.search(line)
        if m:
            hits.append((f.relative_to(root), lineno, m.group(0), line.strip()))

if hits:
    print(f"FOUND {len(hits)} prohibited token(s):")
    for rel, ln, tok, txt in hits[:30]:
        print(f"  {rel}:{ln} [{tok}] {txt}")
    sys.exit(1)
else:
    print(f"CLEAN: 0 prohibited soundness tokens across {len(lean_files)} .lean files.")
PY

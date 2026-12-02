"""Emit rational witnesses. Their correctness is checked by Lean."""
from pathlib import Path
import cmath
import math

def rational(value):
    return f"({round(value * 10**12)}/10^12)"

def pair(value):
    return f"({rational(value.real)}, {rational(value.imag)})"

rows = []
for n in range(1,31):
    q = round(math.log(n)*10**12)/10**12
    z = -q*complex(2.30862,8.91836)
    rows.append(f"  | {n} => ⟨{rational(q)}, {pair(cmath.exp(z/16))}, {pair(cmath.exp(z))}⟩")
Path(__file__).with_name("Rows.lean").write_text("""import LocalModel
noncomputable section
namespace RMap
structure Row where
  q : ℚ
  p : G
  w : G
def row : ℕ → Row
"""+"\n".join(rows)+"""
  | _ => ⟨0,(1,0),(1,0)⟩
end RMap
""")

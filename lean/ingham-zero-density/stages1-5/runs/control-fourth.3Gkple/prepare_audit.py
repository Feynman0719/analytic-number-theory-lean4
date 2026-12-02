from pathlib import Path
import re
modules = 'Arithmetic Energy Polynomials Phase Growth Window Contour FourthMoment Mixed StatementCheck'.split()
audit = ['import StatementCheck','set_option autoImplicit false']
types = ['import StatementCheck','noncomputable section','set_option autoImplicit false',
         'open Fourth Ingham Complex Filter MeasureTheory Set Finset ArithmeticFunction',
         'open scoped Topology LSeries.notation ComplexConjugate','namespace Stage5Types']
for mod in modules:
    src=Path(mod+'.lean').read_text()
    ns='Stage5Check' if mod=='StatementCheck' else 'Fourth'
    for m in re.finditer(r'^(def|theorem) (\w+)\b',src,re.M):
        ident=ns+'.'+m[2]
        audit.append('#print axioms '+ident)
        if m[1]=='theorem':
            audit.append('#check @'+ident)
            types.append(src[m.start():src.index(' :=',m.end())]+' := by sorry')
types.append('end Stage5Types')
Path('Audit.lean').write_text('\n'.join(audit)+'\n')
Path('semantic/Types.lean').write_text('\n\n'.join(types)+'\n')

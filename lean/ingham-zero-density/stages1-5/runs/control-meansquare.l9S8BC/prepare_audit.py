from pathlib import Path
import re
modules = 'FiniteMean Blocks ZetaMajor RightMean Weighted MobiusCancel Sieve Coefficients SharpMean'.split()
pattern = re.compile(r'^(private )?(def|theorem|lemma) (\w+)\b', re.M)
aud = ['import semantic.Certificate', 'set_option autoImplicit false', '#print axioms Stage4Certificate.M', '#print axioms Stage4Certificate.paper_cutoff_and_shift', '#check @Stage4Certificate.paper_cutoff_and_shift']
types = ['import SharpMean', 'open Complex Set MeasureTheory Filter Finset ArithmeticFunction Ingham', 'open scoped Topology','noncomputable section','set_option autoImplicit false','namespace ControlStage4Types']
for mod in modules:
    src = Path(mod+'.lean').read_text()
    for m in pattern.finditer(src):
        private, kind, name = m.groups()
        if private:
            continue
        ident = 'Ingham.'+name
        aud.append('#print axioms '+ident)
        if not private and kind != 'def':
            aud.append('#check @'+ident)
            end = src.index(' :=',m.end())
            types.append(src[m.start():end]+' := by sorry')
types+= ['end ControlStage4Types']
Path('Audit.lean').write_text('\n'.join(aud)+'\n')
Path('semantic/Types.lean').write_text('\n\n'.join(types)+'\n')

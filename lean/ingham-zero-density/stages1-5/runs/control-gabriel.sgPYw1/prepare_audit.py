from pathlib import Path
import re

modules = 'IntegralFamily Pairing Dual Convexity Localizer Windows Recovery Endpoint Interpolation LogWindow Rectangle Stage6Check'.split()
pattern = re.compile(r'^(?:@\[simp\] )?(private )?(def|theorem) (\w+)\b', re.M)
expected = {}
audit = ['import Stage6Check', 'set_option autoImplicit false']
types = ['import Stage6Check', 'noncomputable section', 'set_option autoImplicit false',
         'open Complex Filter MeasureTheory Set ArithmeticFunction Gabriel Ingham Fourth',
         'open scoped Topology', 'namespace IsolatedTypes']
targets = {'finite_interval', 'rectangle_moment', 'rectangle_log', 'paper_moment', 'rectangle_count'}
for module in modules:
    namespace = 'Stage6Check' if module == 'Stage6Check' else 'Gabriel'
    source = Path(module+'.lean').read_text()
    for item in pattern.finditer(source):
        private, kind, name = item.groups()
        symbol = namespace+'.'+name
        if private:
            expected['_private.'+module+'.0.'+symbol] = kind
            continue
        expected[symbol] = kind
        audit.append('#print axioms '+symbol)
        if kind == 'theorem':
            audit.append('#check @'+symbol)
        if name in targets:
            types.append(source[item.start():source.index(' := by\n',item.end())]+' := by sorry')
Path('semantic').mkdir(exist_ok=True)
Path('Audit.lean').write_text('\n'.join(audit)+'\n')
Path('semantic/Types.lean').write_text('\n\n'.join(types+['end IsolatedTypes'])+'\n')
Path('declarations.tsv').write_text(''.join(f'{kind}\t{name}\n' for name,kind in expected.items()))


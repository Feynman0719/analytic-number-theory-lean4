from pathlib import Path
import re
base = Path(__file__).resolve().parent
root = base.parent
targets = {
    'Formula': ['littlewood_formula'],
    'ZetaRectangle': ['zeta_littlewood'],
    'Actual': ['zeta_littlewood_error'],
    'Detector': ['detector_count'],
    'DetectorEdges': ['ingham_rectangle'],
    'RightEdge': ['detector_vertical_error', 'ingham_left_integral'],
}
types = []
checks = []
for module, names in targets.items():
    source = (root / (module + '.lean')).read_text()
    for name in names:
        header = re.search(r'^theorem ' + name + r'\b.*?(?= := by\n)', source, re.M | re.S)[0]
        types.append(header + ' := by sorry')
        checks.append('#check @Ingham.' + name)
prelude = 'import RightEdge\nopen Complex Set Filter Ingham\nopen scoped Topology BigOperators Interval\nset_option autoImplicit false\n'
(base/'Types.lean').write_text(prelude + 'namespace Stage3Audit\n' + '\n\n'.join(types) + '\nend Stage3Audit\n')
(base/'Checks.lean').write_text(prelude + '\n'.join(checks) +
    '\nexample : ∃ a σ T : ℝ, 1/2 ≤ a ∧ a < σ ∧ σ ≤ 1 ∧ 2 ≤ T :=\n  ⟨1/2, 3/4, 2, by norm_num, by norm_num, by norm_num, le_rfl⟩\n')

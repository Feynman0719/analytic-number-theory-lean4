from pathlib import Path
import re
root = Path('../control-survey.Ijp45m/PNT')
for name in ['Rectangle','Mathlib/Analysis/Meromorphic/DivisorSupport','ResidueCalcOnRectangles','RectangleArgumentPrinciple']:
    path = Path('PrimeNumberTheoremAnd') / (name+'.lean')
    s = (root/path).read_text().replace('private theorem sumResiduesIn_eq_finset_of_finite','theorem sumResiduesIn_eq_finset_of_finite').replace('private lemma tendsto_mul_self_of_sub_principal_isBigO_one','lemma tendsto_mul_self_of_sub_principal_isBigO_one').replace('public import Architect','public import Mathlib')
    s = re.sub(r'^blueprint_comment /--.*?-/', '', s, flags=re.M|re.S)
    s = re.sub(r'^@\[blueprint.*?\)\]\s*\n', '', s, flags=re.M|re.S)
    path.parent.mkdir(parents=True,exist_ok=True)
    path.write_text(re.sub(r'(?<![.a-zA-Z_])arctan(?![a-zA-Z_])', 'Real.arctan', s))

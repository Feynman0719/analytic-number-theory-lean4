"""Build the four Stage 1 modules and verify their full public interface."""
import hashlib
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

source = Path(__file__).resolve().parent
modules = ['ShiftedFiber', 'ReducedCongruence', 'ProgressionPoisson', 'AfeShiftBlocks']
drivers = ['Stage1', 'SignatureAudit', 'Inventory']
sources = [name + '.lean' for name in modules + drivers] + ['env.sh', 'kernel.json', 'verify.py']


def manifest(directory, names):
    rows = []
    for name in names:
        digest = hashlib.sha256()
        with (directory / name).open('rb') as stream:
            for chunk in iter(lambda: stream.read(1 << 20), b''):
                digest.update(chunk)
        rows.append(f'{digest.hexdigest()}  {name}\n')
    return ''.join(rows)


def main():
    subprocess.run(['shasum', '-a', '256', '-c', 'SOURCE.sha256'], cwd=source, check=True)
    # Replays use a new sibling with its own logs and kernel inputs.
    if sys.argv[1:] == ['--initial'] and not (source/'RECEIPT.sha256').exists():
        run = source
    elif not sys.argv[1:]:
        run = Path(tempfile.mkdtemp(prefix='conrey-stage1-replay.', dir=source.parent))
        for file in sources + ['SOURCE.sha256']:
            shutil.copyfile(source/file, run/file)
    else:
        raise SystemExit('Use python3 verify.py to replay into a fresh directory.')
    print(run, flush=True)
    cache = run.parent/'levinson-final.fVzy9c'
    pin = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
    mathlib = run.parent/'lean-audit-v4.4ZceTa/mathlib-project/.lake/packages/mathlib'
    revision = subprocess.check_output(['git', '-C', mathlib, 'rev-parse', 'HEAD'], text=True).strip()
    version = subprocess.check_output(['sh', 'env.sh', 'lean', '--version'], cwd=run, text=True)
    if revision != pin or 'version 4.36.0,' not in version:
        raise ValueError((version, revision))
    (run/'version.log').write_text(version + 'Mathlib ' + revision + '\n')
    if (run/'kernel.json').read_bytes() != (cache/'kernel.json').read_bytes():
        raise ValueError('Kernel configuration does not match the pinned reference.')
    with (run/'baseline.log').open('wb') as log:
        for layer in ['levinson-stage1.BLDvlc', 'levinson-stage2a.tu8o1a', 'levinson-stage2b.IUr5pp', cache.name]:
            subprocess.run(['shasum','-a','256','-c','SOURCE.sha256'], cwd=run.parent/layer, stdout=log, check=True)
        subprocess.run(['shasum','-a','256','-c','DEPENDENCIES.sha256'], cwd=cache, stdout=log, check=True)
    original = (run.parent/'conrey-przz-blueprint.tweuk8/Stage1Targets.lean').read_text()
    target_names = ['sum_signed_fibers', 'reduced_congruence', 'progression_poisson', 'branch_shift_hasSum']
    original_types = re.findall(r'^#check (\(∀.*?\))(?=\n\n|\s*\Z)', original, flags=re.M|re.S)
    audit = (run/'SignatureAudit.lean').read_text()
    if len(original_types) != len(target_names) or any(
        f'example : {goal} := @Conrey.{name}' not in audit for name, goal in zip(target_names, original_types)
    ):
        raise ValueError('Original target text mismatch.')
    forbidden = 'sorry admit axiom opaque unsafe partial native_decide implemented_by extern trustCompiler'.split()
    pattern = re.compile(r'\b(?:'+'|'.join(forbidden)+r')\b')
    logs = []
    def invoke(argv, name):
        with (run/name).open('wb') as output:
            subprocess.run(['sh','env.sh',*argv], cwd=run, stdout=output, stderr=subprocess.STDOUT, check=True)
        logs.append(name)
    lean = ['lean', '-DautoImplicit=false', '-DwarningAsError=true']
    for m in modules + ['Stage1']:
        invoke(lean + ['-o',m+'.olean',m+'.lean'],m+'.log')
    invoke(lean+['SignatureAudit.lean'], 'signatures.log')
    invoke(lean+['Inventory.lean'], 'decls.txt')
    names = (run/'decls.txt').read_text().splitlines()
    declared = set()
    for m in modules:
        declared.update('Conrey.'+n for n in re.findall(r'^(?:theorem|def) (\w+)', (run/(m+'.lean')).read_text(), re.M))
    if set(names) != declared or len(set(names)) != len(names):
        raise ValueError(('Public declaration inventory', declared.symmetric_difference(names)))
    (run/'Audit.lean').write_text('import Stage1\n'+''.join('#print axioms '+n+'\n' for n in names))
    files = [m+'.lean' for m in modules+drivers] + ['Audit.lean']
    scan = ['tokens: '+' '.join(forbidden)]
    for name in files:
        hits = pattern.findall((run/name).read_text())
        if hits:
            raise ValueError((name,hits))
        scan.append(name+' 0')
    (run/'static-scan.log').write_text('\n'.join(scan)+'\n')
    invoke(lean+['Audit.lean'], 'axioms.log')
    rows=(run/'axioms.log').read_text().splitlines()
    if len(rows) != len(names):
        raise ValueError('Missing axiom output.')
    allowed={'propext','Classical.choice','Quot.sound'}
    for name, row in zip(names,rows):
        if row == f"'{name}' does not depend on any axioms":
            continue
        match=re.fullmatch(re.escape(f"'{name}' depends on axioms: ")+r'\[([^\]]*)\]',row)
        if not match or set(match[1].split(', '))-allowed:
            raise ValueError(row)
    print(f'{len(names)} public declarations passed the axiom audit. Exporting.',flush=True)
    with (run/'proofs.ndjson').open('wb') as out, (run/'export.log').open('wb') as err:
        subprocess.run(['sh','env.sh','leanexport','Stage1','--',*names],cwd=run,stdout=out,stderr=err,check=True)
    invoke(['nanoda_bin','kernel.json'], 'nanoda.log')
    checked=re.search(r'^Checked ([1-9][0-9]*) declarations with no errors$',(run/'nanoda.log').read_text(),re.M)
    if not checked:
        raise ValueError('Missing strict kernel success record.')
    receipts=['SOURCE.sha256','proofs.ndjson','kernel.json','Audit.lean','version.log','baseline.log','static-scan.log','export.log',*logs]
    receipts += [m+'.olean' for m in modules+['Stage1']]
    (run/'RECEIPT.sha256').write_text(manifest(run,receipts))
    subprocess.run(['shasum','-a','256','-c','RECEIPT.sha256'],cwd=run,check=True)
    print(checked[0],flush=True)


if __name__ == '__main__':
    main()

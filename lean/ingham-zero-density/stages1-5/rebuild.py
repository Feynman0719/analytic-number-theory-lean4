"""Rebuild the archived proof modules against a pinned Mathlib checkout."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
STAGES = {
    'control-ingham.rLK6G6': 'ZeroCount',
    'control-littlewood.TQHlvl': (
        'ZeroCount PrimeNumberTheoremAnd/Rectangle PrimeNumberTheoremAnd/Mathlib/Analysis/Meromorphic/DivisorSupport '
        'PrimeNumberTheoremAnd/ResidueCalcOnRectangles PrimeNumberTheoremAnd/RectangleArgumentPrinciple '
        'GrowthInput Littlewood Edges Branch Formula ZetaRectangle Boundary JensenEdge Actual WeightShift Detector '
        'Mollifier DetectorEdges RightEdge Audit'
    ),
    'control-meansquare.l9S8BC': (
        'Expdb/Basic/Definitions Expdb/Fourier/Bump Expdb/Fourier/L2Integral FiniteMean Blocks ZetaMajor RightMean '
        'Weighted MobiusCancel Sieve Coefficients SharpMean semantic/Certificate Audit'
    ),
    'control-fourth.3Gkple': 'Arithmetic Energy Polynomials Phase Growth Window Contour FourthMoment Mixed StatementCheck Audit',
    'control-gabriel.sgPYw1': 'IntegralFamily Pairing Dual Convexity Localizer Windows Recovery Endpoint Interpolation LogWindow Rectangle Stage6Check Audit',
}
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--packages', type=Path, default=ROOT/'.lake/packages', help='existing Lake packages directory with compiled Mathlib')
parser.add_argument('--kernel', action='store_true', help='also check each export with leanexport and nanoda_bin on PATH')
args = parser.parse_args()
packages = args.packages.resolve()
manifest = json.loads((ROOT/'lake-manifest.json').read_text())
libs = []
for pkg in manifest['packages']:
    checkout = packages/pkg['name']
    revision = subprocess.check_output(['git','-C',str(checkout),'rev-parse','HEAD'],text=True).strip()
    if revision != pkg['rev']:
        raise SystemExit(f"Revision mismatch for {checkout}: {revision}")
    lib = checkout/'.lake/build/lib/lean'
    if lib.is_dir():
        libs.append(lib)
if not (packages/'mathlib/.lake/build/lib/lean/Mathlib.olean').is_file():
    raise SystemExit('Compiled Mathlib is required. Run lake exe cache get in the extracted project.')
lean = shutil.which('lean')
if not lean:
    raise SystemExit('Add the pinned Lean toolchain to PATH.')
version = subprocess.check_output([lean,'--version'],cwd=ROOT,text=True).strip()
if 'version 4.36.0,' not in version:
    raise SystemExit(version)
if args.kernel:
    export = shutil.which('leanexport')
    kernel = shutil.which('nanoda_bin')
    if not export or not kernel:
        raise SystemExit('--kernel requires leanexport and nanoda_bin on PATH')
build = Path(tempfile.mkdtemp(prefix='build-',dir=ROOT))
print(build, version, sep='\n',flush=True)
previous = []
for stage, modules in STAGES.items():
    src = ROOT/'runs'/stage
    dest = build/stage
    dest.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[dest,*reversed(previous),*libs])))
    print(stage,flush=True)
    with (dest/'compile.log').open('w') as log:
        for mod in modules.split():
            obj = dest/(mod+'.olean')
            obj.parent.mkdir(parents=True,exist_ok=True)
            print(mod,file=log,flush=True)
            subprocess.run([lean,'-DwarningAsError=true','-o',str(obj),mod+'.lean'],check=True,
                           cwd=src,env=env,stdout=log,stderr=subprocess.STDOUT)
    if args.kernel:
        main = modules.split()[-1]
        # Use exactly the exported declarations of the original stage.
        decls = [l.split()[-1] for l in (src/(main+'.lean')).read_text().splitlines() if l.startswith('#print axioms ')]
        if main == 'ZeroCount':
            decls = ['Ingham.zeroRegion_finite','Ingham.multiplicity_spec','Ingham.zeroCount_le_iff']
        if not decls:
            raise ValueError(stage)
        stream = dest/'proofs.ndjson'
        with stream.open('wb') as out:
            subprocess.run([export,main,'--',*decls],cwd=dest,env=env,stdout=out,check=True)
        with (dest/'kernel.log').open('w') as log:
            subprocess.run([kernel,str(src/'kernel.json')],cwd=dest,env=env,stdout=log,stderr=subprocess.STDOUT,check=True)
        print((dest/'kernel.log').read_text().strip().splitlines()[-1],flush=True)
        stream.unlink()
    previous.append(dest)
print('All five stages passed.',flush=True)

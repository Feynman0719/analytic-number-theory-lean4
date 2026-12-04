#!/usr/bin/env python3
"""Incremental, isolated multi-project Lean 4 verifier for analytic-number-theory-lean4.

Compiles each project into `.lake/verify_build/<project>` using `lake env`
(avoiding module-name collisions like `ZeroCount` or `Gaussian` across projects)
and verifies `#print axioms` for every flagship theorem.
"""

from __future__ import annotations

import argparse
import fcntl
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
BUILD_ROOT = ROOT / ".lake" / "verify_build"

ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

# Ordered list of (project_name, [source_dirs_in_order], [(module, [decls])])
# External project dependencies are listed in build order.
PROJECTS = [
    {
        "name": "newman",
        "dirs": [ROOT / "lean/newman-conjecture"],
        "deps": [],
        "exclude": set(),
        "axioms": [
            ("NewmanMain", [
                "Newman.infinitely_many_nonreal_zeros",
                "Newman.nonreal_zero_set_infinite",
                "Newman.realZeroTimes_nonnegative",
                "Newman.newman_conjecture",
            ]),
        ],
    },
    {
        "name": "ingham",
        "dirs": [
            ROOT / "lean/ingham-zero-density/stages1-5/runs/control-ingham.rLK6G6",
            ROOT / "lean/ingham-zero-density/stages1-5/runs/control-littlewood.TQHlvl",
            ROOT / "lean/ingham-zero-density/stages1-5/runs/control-meansquare.l9S8BC",
            ROOT / "lean/ingham-zero-density/stages1-5/runs/control-fourth.3Gkple",
            ROOT / "lean/ingham-zero-density/stages1-5/runs/control-gabriel.sgPYw1",
            ROOT / "lean/ingham-zero-density/stage6/control-stage6.9mTAxi",
        ],
        "deps": [],
        "exclude": {"Audit", "Checks"},
        "axioms": [
            ("TargetDraft", ["control_ingham_density"]),
            ("FourthMoment", ["Fourth.shifted_fourth_moment"]),
        ],
    },
    {
        "name": "short-interval-primes",
        "dirs": [ROOT / "lean/short-interval-primes"],
        "deps": ["ingham"],
        "exclude": set(),
        "axioms": [
            ("TargetDraft", ["control_ingham_short_primes"]),
        ],
    },
    {
        "name": "levinson",
        "dirs": [
            ROOT / "lean/levinson-one-third/stage1",
            ROOT / "lean/levinson-one-third/stage2a",
            ROOT / "lean/levinson-one-third/stage2b",
            ROOT / "lean/levinson-one-third/final",
        ],
        "deps": ["short-interval-primes", "ingham"],
        "exclude": {"Audit", "SignatureAudit"},
        "axioms": [
            ("LevinsonFinal", ["Levinson.proportion_gt_one_third"]),
        ],
    },
    {
        "name": "mr2016",
        "dirs": [
            ROOT / "lean/mr2016-theorem-1/stage1",
            ROOT / "lean/mr2016-theorem-1/stage2",
            ROOT / "lean/mr2016-theorem-1/stage3",
            ROOT / "lean/mr2016-theorem-1/stage4",
            ROOT / "lean/mr2016-theorem-1/final",
        ],
        "deps": ["short-interval-primes", "ingham"],
        "exclude": {"Audit", "MR5Audit", "TheoremOneAudit"},
        "axioms": [
            ("MR2016TheoremOne", ["MR2016.theorem_1"]),
        ],
    },
    {
        "name": "rmap-b1a",
        "dirs": [ROOT / "lean/rmap-barriers/b1a-davenport-heilbronn"],
        "deps": [],
        "exclude": set(),
        "axioms": [
            ("Check", ["RMap.plusFE", "RMap.minusFE", "RMap.f2_zero"]),
        ],
    },
    {
        "name": "rmap-b2a",
        "dirs": [ROOT / "lean/rmap-barriers/b2a-continuous-beurling"],
        "deps": [],
        "exclude": set(),
        "axioms": [
            ("Check", ["B2.continuous_beurling_counterexample"]),
        ],
    },
    {
        "name": "rlang",
        "dirs": [ROOT / "lean/rmap-barriers/rlang-weil-witness"],
        "deps": ["rmap-b2a"],
        "exclude": set(),
        "axioms": [
            ("B2WeilWitness", ["RLang.continuous_beurling_weil_witness"]),
        ],
    },
    {
        "name": "conrey-przz-stage1",
        "dirs": [ROOT / "lean/conrey-przz-stage1"],
        "deps": ["levinson", "short-interval-primes", "ingham"],
        "exclude": {"Audit", "Inventory", "SignatureAudit"},
        "axioms": [
            ("Stage1", [
                "Conrey.sum_signed_fibers",
                "Conrey.progression_poisson",
                "Conrey.branch_shift_hasSum",
            ]),
        ],
    },
    {
        "name": "pritsker-problem-1-4",
        "dirs": [ROOT / "lean/pritsker-problem-1-4"],
        "deps": [],
        "exclude": {"AxiomCheck", "AxiomCheckFull"},
        "axioms": [
            ("PritskerProblem14", [
                "PritskerProblem14.int_poly_potential_bound_of_ne_zero",
                "PritskerProblem14.int_poly_potential_bound_all",
                "PritskerProblem14.rational_witness_two_fifths",
                "PritskerProblem14.pritsker_sup_lt_one_rational_witness",
                "PritskerProblem14.pritsker_problem_1_4_global_max",
            ]),
            ("PritskerProblem14Full", [
                "PritskerProblem14.exists_optimal_u_star",
                "PritskerProblem14.h_max_of_harmonic_max_principle",
                "PritskerProblem14.pritsker_problem_1_4_upgraded",
                "PritskerProblem14.pritsker_jacobi_attainment",
            ]),
        ],
    },
    {
        "name": "grh-lean-improvements",
        "dirs": [ROOT / "lean/grh-lean-improvements"],
        "deps": [],
        "exclude": set(),
        "axioms": [
            ("PositiveTypeBypass", ["PositiveTypeBypass.card_mul_sum_det_eq_zero_le"]),
            ("FewTranslatesBypass", [
                "FewTranslatesBypass.isSpread_tight_of_second_moment",
                "FewTranslatesBypass.isSpread_of_second_moment",
            ]),
            ("TwoStageGreedy", [
                "FewTranslatesBypass.IsTightSpread.exists_few_two_stage_master",
                "FewTranslatesBypass.IsTightSpread.exists_few_le_finrank_iSup_range_tight",
                "FewTranslatesBypass.IsTightSpread.exists_few_b4_regime",
                "FewTranslatesBypass.isSpread_of_second_moment_compat",
            ]),
        ],
    },
    {
        "name": "cubefree-short-intervals",
        # The finite cell certificates evaluate powers up to 2^938.
        "lean_options": ["-j", "1", "-Dexponentiation.threshold=2000"],
        # These roots are flat import directories, even when physically nested.
        "recursive": False,
        "dirs": [
            ROOT / "lean/cubefree-short-intervals",
            ROOT / "lean/cubefree-short-intervals/continuation",
            ROOT / "lean/cubefree-short-intervals/geometric",
            ROOT / "lean/cubefree-short-intervals/geometric/compact",
            ROOT / "lean/cubefree-short-intervals/optimal",
            ROOT / "lean/cubefree-short-intervals/optimal/secondary",
        ],
        "deps": [],
        "exclude": {"Audit", "InheritedAudit"},
        "axioms": [
            ("OptimalCubefree", ["Cubefree.cubefree_short_interval_iff"]),
            ("ImprovedCubefree", [
                "Cubefree.Improved.one_from_200",
                "Cubefree.Improved.half_from_675",
            ]),
            ("TailCases", ["Cubefree.Improved.third_above_million"]),
        ],
    },
    {
        "name": "fourier-extremal-cplus4-upper",
        "lean_options": ["-j", "1"],
        "dirs": [ROOT / "lean/fourier-extremal-cplus4/upper"],
        "deps": [],
        "exclude": {"Audit"},
        "axioms": [
            ("FourierResult", ["SplineGap.unconditional"]),
            ("PrimeResult", ["SplineGap.witnessMargin", "SplineGap.primeInterval"]),
        ],
    },
    {
        "name": "fourier-extremal-cplus4-dual",
        "lean_options": ["-j", "1"],
        "dirs": [ROOT / "lean/fourier-extremal-cplus4/dual"],
        "deps": ["fourier-extremal-cplus4-upper"],
        "exclude": {"NumericalAudit"},
        "axioms": [
            ("DualNumerical", ["SplineGap.Dual.unconditionalTwoSided"]),
        ],
    },
    {
        "name": "pair-correlation-c1",
        "dirs": [ROOT / "lean/pair-correlation-c1/src"],
        "deps": [],
        "exclude": {"SignatureAudit"},
        "axioms": [
            ("PairCorrelation", [
                "PairCorrelation.C1_two_sided",
                "PairCorrelation.exact_method_ceiling",
                "PairCorrelation.method_ceiling",
                "PairCorrelation.RH_simple",
            ]),
        ],
    },
    {
        "name": "cmqr-extremal-half",
        "lean_options": ["-j", "1"],
        "dirs": [ROOT / "lean/cmqr-extremal-series/half"],
        "deps": ["fourier-extremal-cplus4-upper"],
        "exclude": {"SignatureAudit", "MethodAudit", "PrimalAudit"},
        "axioms": [
            ("TwoSided", ["CMQR.D_half_two_sided"]),
            ("Three", ["CMQR.Three.numerical"]),
            ("Arithmetic", ["CMQR.cubicNonresidue"]),
            ("Progressions", ["CMQR.leastPrimeBound"]),
        ],
    },
    {
        "name": "cmqr-extremal-series",
        "lean_options": ["-j", "1"],
        "dirs": [ROOT / "lean/cmqr-extremal-series/series"],
        "deps": ["cmqr-extremal-half", "fourier-extremal-cplus4-upper"],
        "exclude": {"SeriesAudit"},
        "axioms": [
            ("APResult", ["CMQR.D_three_two_sided"]),
            ("ThirdResult", ["CMQR.D_third_two_sided"]),
            ("QuarterResult", ["CMQR.D_quarter_two_sided"]),
            ("SeriesArithmetic", [
                "CMQR.leastPrimeSeries",
                "CMQR.quarticNonresidue",
                "CMQR.quinticNonresidue",
            ]),
        ],
    },
    {
        "name": "rh-prime-gap-tail",
        "lean_options": ["-j", "1"],
        "dirs": [ROOT / "lean/rh-prime-gap-tail/src"],
        "deps": [],
        "exclude": {"SignatureAudit"},
        "axioms": [
            ("TailExtremal", ["PrimeTail.M_two_sided"]),
            ("TailTransfer", ["PrimeTail.uniform_tail"]),
            ("TailMoment", ["PrimeTail.second_moment_limsup", "PrimeTail.second_moment_lt"]),
        ],
    },
]

IMPORT_RE = re.compile(r"^\s*(?:public\s+|meta\s+|private\s+)*import\s+([A-Za-z0-9_.]+)")


def get_base_env() -> tuple[str, str]:
    lean_bin = subprocess.run(
        ["lake", "env", "which", "lean"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()
    raw_lp = subprocess.run(
        ["lake", "env", "printenv", "LEAN_PATH"],
        cwd=ROOT,
        capture_output=True,
        text=True,
        check=True,
    ).stdout.strip()
    root_build = str((ROOT / ".lake" / "build" / "lib" / "lean").resolve())
    filtered = [
        p for p in raw_lp.split(os.pathsep)
        if p and str(Path(p).resolve()) != root_build
    ]
    return lean_bin, os.pathsep.join(filtered)


def discover_modules(
    dirs: list[Path], exclude: set[str], *, recursive: bool = True,
) -> dict[str, Path]:
    """Map Lean module name (e.g. 'Foo' or 'PrimeNumberTheoremAnd.Foo') -> .lean Path."""
    mods: dict[str, Path] = {}
    for d in dirs:
        sources = d.rglob("*.lean") if recursive else d.glob("*.lean")
        for f in sorted(sources):
            rel = f.relative_to(d)
            mod = ".".join(rel.with_suffix("").parts)
            if mod in exclude or f.stem in exclude:
                continue
            previous = mods.get(mod)
            if previous is not None and previous.read_bytes() != f.read_bytes():
                raise ValueError(f"Conflicting sources for module {mod}: {previous} and {f}")
            mods[mod] = f
    return mods


def topo_sort(mods: dict[str, Path]) -> list[str]:
    deps: dict[str, list[str]] = {}
    for mod, path in mods.items():
        dlist = []
        for line in path.read_text(encoding="utf-8", errors="ignore").splitlines():
            m = IMPORT_RE.match(line)
            if m:
                imp = m.group(1)
                if imp in mods and imp != mod:
                    dlist.append(imp)
        deps[mod] = dlist

    order: list[str] = []
    state: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=done

    def dfs(u: str) -> None:
        st = state.get(u, 0)
        if st == 2:
            return
        if st == 1:
            raise RuntimeError(f"Cyclic import involving {u}")
        state[u] = 1
        for v in deps[u]:
            dfs(v)
        state[u] = 2
        order.append(u)

    for m in sorted(mods):
        dfs(m)
    return order


AXIOM_REPORT = re.compile(
    r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
)


def check_axioms(output: str, declarations: list[str]) -> None:
    expected = set(declarations)
    checked = set()
    for line in output.splitlines():
        message = json.loads(line)
        if message["severity"] != "information":
            raise ValueError(message["data"])
        report = AXIOM_REPORT.fullmatch(message["data"].strip())
        if report is None:
            raise ValueError(f"Unrecognized axiom report: {message['data']}")
        name, names = report.groups()
        if name not in expected or name in checked:
            raise ValueError(f"Unexpected or duplicate axiom report for {name}")
        used = {axiom.strip() for axiom in (names or "").split(",") if axiom.strip()}
        bad = used - ALLOWED_AXIOMS
        if bad:
            raise ValueError(f"Disallowed axioms for {name}: {', '.join(sorted(bad))}")
        print(f"  {message['data'].strip()}")
        checked.add(name)
    if checked != expected:
        raise ValueError(f"Missing axiom reports for {', '.join(sorted(expected - checked))}")


def file_digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def compile_project(
    proj: dict, lean_bin: str, base_lean_path: str, environment: dict, builds: dict[str, str]
) -> str:
    name = proj["name"]
    lean_options = proj.get("lean_options", [])
    out_dir = BUILD_ROOT / name
    mods = discover_modules(proj["dirs"], proj["exclude"], recursive=proj.get("recursive", True))
    order = topo_sort(mods)
    dependencies = {dep: builds[dep] for dep in proj["deps"]}
    inputs = json.dumps({
        "environment": environment,
        "dependencies": dependencies,
        "modules": {
            mod: [str(path.relative_to(ROOT)), file_digest(path)] for mod, path in mods.items()
        },
    }, sort_keys=True).encode()
    build_id = hashlib.sha256(inputs).hexdigest()
    stamp = out_dir / "build-id"
    outputs = {
        mod: out_dir / Path(*mod.split(".")).with_suffix(".olean") for mod in order
    }
    cached = (
        stamp.is_file()
        and stamp.read_text().strip() == build_id
        and all(olean.is_file() for olean in outputs.values())
    )

    dep_paths = [str(BUILD_ROOT / dep) for dep in dependencies]
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(out_dir), *dep_paths, base_lean_path])
    if cached:
        print(f"\n=== [{name}] Reusing {len(order)} modules ===")
    else:
        print(f"\n=== [{name}] Building {len(order)} modules ===")
        if out_dir.exists():
            shutil.rmtree(out_dir)
        out_dir.mkdir()
        for index, (mod, olean) in enumerate(outputs.items(), 1):
            print(f"  [{name} {index}/{len(outputs)}] {mod}", flush=True)
            src = mods[mod]
            olean.parent.mkdir(parents=True, exist_ok=True)
            cmd = [
                lean_bin, "-DwarningAsError=true", *lean_options,
                "-o", str(olean), str(src),
            ]
            res = subprocess.run(cmd, cwd=ROOT, env=env, capture_output=True, text=True)
            if res.returncode != 0:
                print(
                    f"FAILED compiling {mod} ({src}, return code {res.returncode}):",
                    file=sys.stderr,
                )
                print(res.stdout, file=sys.stderr)
                print(res.stderr, file=sys.stderr)
                sys.exit(1)
        stamp.write_text(build_id + "\n")

    for mod, decls in proj["axioms"]:
        print(f"  [{name}] Auditing {mod}", flush=True)
        snippet = f"import {mod}\n" + "\n".join(f"#print axioms {d}" for d in decls) + "\n"
        res = subprocess.run(
            [lean_bin, *lean_options, "--json", "--stdin"],
            cwd=ROOT,
            env=env,
            input=snippet,
            capture_output=True,
            text=True,
        )
        try:
            if res.returncode != 0:
                raise ValueError((res.stdout + res.stderr).strip())
            check_axioms(res.stdout, decls)
        except (ValueError, KeyError, TypeError) as error:
            print(f"FAILED axiom check for {mod}: {error}", file=sys.stderr)
            sys.exit(1)
    return build_id


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("--project", action="append", default=[], help="Run only named project(s)")
    parser.add_argument("projects", nargs="*", help="Optional positional project name(s)")
    args = parser.parse_args()

    by_name = {p["name"]: p for p in PROJECTS}
    requested = list(args.project) + list(args.projects)
    selected: set[str] | None = None
    if requested:
        unknown = [x for x in requested if x not in by_name]
        if unknown:
            print(f"ERROR: Unknown project(s): {unknown}", file=sys.stderr)
            sys.exit(1)
        selected = set()
        stack = list(requested)
        while stack:
            cur = stack.pop()
            if cur in selected:
                continue
            selected.add(cur)
            stack.extend(by_name[cur]["deps"])

    lean_bin, base_lean_path = get_base_env()
    environment = {
        "compiler": subprocess.check_output([lean_bin, "--version"], text=True).strip(),
        "lean_path": base_lean_path,
        "inputs": {
            name: file_digest(ROOT / name)
            for name in ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "scripts/verify_all.py")
        },
    }
    print(environment["compiler"])
    BUILD_ROOT.mkdir(parents=True, exist_ok=True)
    builds: dict[str, str] = {}
    with (BUILD_ROOT / ".lock").open("a") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX)
        for proj in PROJECTS:
            if selected is None or proj["name"] in selected:
                builds[proj["name"]] = compile_project(
                    proj, lean_bin, base_lean_path, environment, builds
                )
    print("\nALL SELECTED PROJECTS VERIFIED SUCCESSFULLY.")


if __name__ == "__main__":
    main()

"""Private, single Lake build. The production checkout and Crystal masters stay read-only."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
EFT = HERE.parents[1]
LIB = Path(os.getenv("EFT_LAKE", Path.home() / "VirtualFiles/Lake/NewMagik"))
MODULES = ("Asym4ExpAnd36BoxTailBridge", "GRH19bTschirnhausD9To10AndAsym4Tail", "StieltjesWeylUniformCubicBound", "DirectRHVPole19PrimorialAndFejerB1")
NS = "ExactFlickerTheorem.Research.GRH19bAsym4WeylAndFejerB1."
BAN = re.compile(r"\b(sorry|admit|omega|decide|native_decide|bv_decide|lia|grind|axiom|maxRecDepth|maxHeartbeats|override|unsafe|extern)\b")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def run(args, work, env, src=None):
    r = subprocess.run(args, cwd=work, env=env, input=src, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if r.returncode:
        raise RuntimeError(r.stdout[-6000:])
    return r.stdout


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def reject_float(s):
    raise ValueError(s)


def replay(env):
    check_grids = "from build_grids import build, Path; assert build()==Path('grid_inputs.json').read_text()"
    run([sys.executable, "-B", "-c", check_grids],HERE,env)
    print("Integer grids and pre-rounding dipoles rebuilt",flush=True)
    cmd = [sys.executable, "-B", HERE / "replay.py"]
    a, b = [subprocess.check_output(cmd, cwd=HERE, env=env) for _ in range(2)]
    assert a == b == (HERE / "receipt_grh19b.json").read_bytes()
    data = json.loads(a, parse_float=reject_float, parse_constant=reject_float)
    assert data["all_checks_ok"] and data["mission"] == "P5-GRH-V345B-ASYM4-WEYL-FEJER-CAPSTONE"
    assert (json.dumps(data, indent=2, sort_keys=True) + "\n").encode() == a
    print("Two replays match the sealed receipt", flush=True)
    run([sys.executable,"-B",HERE/"generate.py"],HERE,env)
    independent = "Verified exact Lean tables against survey and grids "+digest(HERE/"grid_inputs.json")
    print(independent, flush=True)
    return [independent, f"Replays 2/2 rational JSON {len(a)} bytes {sha256(a).hexdigest()}",
            *[f"{p.name} {digest(p)}" for p in sorted(HERE.glob("*.py"))]]


DRIVER = """import RiemannHypothesis.Research.GRH19bStieltjesJacobi.StieltjesJacobiHyperbolicity
open ExactFlickerTheorem.Research.V338

def main : IO Unit := do
  let stream ← IO.getStdin
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let some row := (line.trimAscii.toString.splitOn " ").mapM String.toInt?
      | throw (IO.userError "integer coefficients required")
    let p := readSurveyPolynomial 24 row.toArray
    IO.println s!"{p.natDegree} {checkStieltjesPos p}"
"""


def executable_cases(work,env):
    obj = json.loads((HERE/'receipt_grh19b.json').read_text(),parse_float=reject_float)
    SCALE = obj['weyl']['scale']
    samples = [r["coef"] for r in obj["weyl"]["cells"]]
    assert len(samples)==147
    want = [str(len(s)-1)+' true' for s in samples]
    for bad in ([1,0,1], [0,0,1], [-1,0,2], [0]):
        samples.append([x*SCALE for x in bad])
        want.append(str(len(bad)-1)+' false')
    # Put a rejection inside the grid as well as at the end.
    samples[3],samples[-1]=samples[-1],samples[3]
    want[3],want[-1]=want[-1],want[3]
    payload = ''.join(' '.join(map(str,s))+'\n' for s in samples)
    harness = work / 'Read.lean'
    harness.write_text(DRIVER)
    answers = [run(['lean','--run','Read.lean'],work,env,payload) for _ in range(2)]
    assert answers[0] == answers[1] and answers[0].splitlines()==want
    return ('Lean checkStieltjesPos twice, 147 survey + 4 rejection controls PASS '
            + sha256(answers[0].encode()).hexdigest())


def verify(work, env):
    dest = work / ".lake/build/lib/lean"
    dest.mkdir(parents=True)
    for root in [LIB / "build/lib/lean", *sorted((LIB / "packages").glob("*/.lake/build/lib/lean"))]:
        for src in root.iterdir():
            assert src.name.split(".")[0] not in MODULES
            link = dest / src.name
            if not link.exists() and not link.is_symlink():
                link.symlink_to(src)
    roots = ", ".join(chr(96) + m for m in MODULES)
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage grhasym4\n"
                                        "lean_lib Asym4Proof where\n  roots := #[" + roots + "]\n")
    decls, kinds = [], Counter()
    for mod in MODULES:
        path = HERE / (mod + ".lean")
        src = path.read_text()
        assert len(src.splitlines()) < {MODULES[0]:450, MODULES[2]:300}.get(mod,900) and not BAN.search(src), mod
        assert re.findall(r"(?m)^set_option.*$", src) == ["set_option autoImplicit false"]
        for kind, name in re.findall(r"(?m)^(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive)\s+([\w.]+)", src):
            decls.append(NS + name)
            kinds[kind] += 1
        shutil.copyfile(path, work / path.name)
    log = [run(["lean", "--version"], work, env).strip(), str(dict(kinds))]
    print(run(["lake", "build", "Asym4Proof", "--wfail"], work, env)[-500:], flush=True)
    log.append("Private lake build Asym4Proof --wfail PASS")
    env = dict(env, LEAN_PATH=str(dest))
    def check(mod):
        run(["leanchecker", mod], work, env)
        file = work / (mod + ".lean")
        artifact = dest / (mod + ".olean")
        assert artifact.is_file() and not artifact.is_symlink()
        assert digest(file) == digest(HERE / file.name)
        print(mod, "leanchecker PASS", flush=True)
        return (f"{mod} {len(file.read_text().splitlines())} lines  leanchecker PASS\n"
                f" source {digest(file)}\n olean {artifact.stat().st_size} bytes {digest(artifact)}")
    with ThreadPoolExecutor(max_workers=2) as pool:
        log.extend(pool.map(check, MODULES))
    stdin = ["lean", "-DwarningAsError=true", "--stdin"]
    imports = "".join(f"import {mod}\n" for mod in MODULES)
    targets = """set_option autoImplicit false
namespace ExactFlickerTheorem.Research.GRH19bAsym4WeylAndFejerB1
#check @exp_negative_fourth_order
#check @exp_positive_fourth_order
#check @negative_window_sandwich
#check @compressed_36box_tail_partition
#check @d9_to_d10_tschirnhaus_and_asym4_36box_cover
#check @zero_gap_census
#check @d5_to_d10_full_zero_gap_cover
#print inRange
#print FrontInput
#print AsymInput
#print NodeRow
#check @node_tail
#check @interior_ivt
#check @canonical_top
#print LegacyInput
#print V338.FrontEnclosed
#print V338.TailRow
#print V331.d5Enclosed
#check @uniform_all_degree_weyl_cubic_threshold
#check @diag_sharpness_alpha_three
#check @jensen_of_uniform_cubic_weyl
#check @three_fifths_weil_floor_19primorial
#check @v_pole_19primorial_and_fejer_b1_compact_capstone
#check @dipole19_rounding
#print sourceTail
#check @gaussian_prime_tail_envelope
#check @fixed_width_survey_tail
#check @fixed_center_decay
end ExactFlickerTheorem.Research.GRH19bAsym4WeylAndFejerB1
"""
    signatures = run(stdin, work, env, imports+targets)
    (HERE / "compiled_signatures.txt").write_text(signatures)
    log.append(f"Compiled signatures {digest(HERE / 'compiled_signatures.txt')}")
    print('Checking the actual rational Lean verifier twice',flush=True)
    log.append(executable_cases(work, env))
    print(log[-1],flush=True)
    log.append("Exact public type checks PASS for all four requested declarations")
    result = run(stdin, work, env, imports + "".join("#print axioms " + d + "\n" for d in decls))
    facts = re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", result)
    assert len(facts) == len(decls) and set(decls) == {n for n, _ in facts}, result
    assert all(set(re.findall(r"[\w.]+", names)) <= ALLOWED for _, names in facts)
    log += [f"{len(facts)} named declarations audited against {sorted(ALLOWED)}", result.strip()]
    print(log[-2], flush=True)
    return log


def main():
    assert __debug__ and {p.stem for p in HERE.glob("*.lean")} == set(MODULES)
    env = dict(os.environ, ELAN_TOOLCHAIN="leanprover/lean4:v4.36.0-rc1", PYTHONDONTWRITEBYTECODE="1")
    env.pop("LEAN_PATH", None)
    base = HERE / ".work/.lake"
    base.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=base) as folder:
        env["TMPDIR"] = str(base)
        with ThreadPoolExecutor(max_workers=1) as pool:
            replays = pool.submit(replay, env)
            log = verify(Path(folder), env)
            log.extend(replays.result())
        run([sys.executable, "-B", HERE / "audit_crystal.py"], HERE, env)
    env["TMPDIR"] = str(base)
    audit = json.loads(run([sys.executable, "-B", EFT / "Tracking/Build_Audits/audit_nff_research_lab.py",
                            ".", "--mode", "eft", "--require-receipt", "--json"], HERE, env))
    assert audit["passed"] and audit["violation_count"] == 0, audit
    (HERE / "eft_audit.txt").write_text(json.dumps(audit, indent=2, sort_keys=True) + "\n")
    log.extend(["EFT audit PASS 0 violations", "Private Crystal PASS 4/4 names, 4/4 grounded, 0 unused, 0 tombstones"])
    print("EFT + Crystal PASS. Comparing protected inputs", flush=True)
    shelf = EFT.parent / 'EFT_Precomputed_Space/theorem_crystal'
    masters = sorted(shelf.glob('*_ro.sqlite'))
    assert len(masters)==6
    now = ''.join(f'{digest(p)}  {os.path.relpath(p,EFT)}\n' for p in masters)
    (HERE / "crystal_final.sha256").write_text(now)
    assert now == (HERE/"crystal_masters.sha256").read_text()
    result = run(["sha256sum","-c",str(HERE/"crystal_masters.sha256")], EFT, env)
    assert result.count(": OK")==6
    log.extend(["6/6 master SHA-256 values unchanged",result.strip()])
    (HERE / "kernel_audit.txt").write_text("\n".join(log) + "\n")
    print(log[-2], flush=True)


if __name__ == "__main__":
    main()

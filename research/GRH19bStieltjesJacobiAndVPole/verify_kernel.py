"""Private, single Lake build. The production checkout and Crystal masters stay read-only."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import gzip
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
MODULES = ("StieltjesJacobiHyperbolicity", "StieltjesWeylTransfer", "GRH19bTschirnhausD6To8ZeroGap", "DirectRHVPole510510AndDipoleLadder")
NS = "ExactFlickerTheorem.Research.V338."
BAN = re.compile(r"\b(sorry|admit|omega|decide|native_decide|bv_decide|lia|axiom|maxRecDepth|maxHeartbeats|override|unsafe|extern)\b")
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
    cmd = [sys.executable, "-B", HERE / "replay.py"]
    a, b = [subprocess.check_output(cmd, cwd=HERE, env=env) for _ in range(2)]
    assert a == b == (HERE / "receipt_stieltjes.json").read_bytes()
    data = json.loads(a, parse_float=reject_float, parse_constant=reject_float)
    assert data["all_checks_ok"] and data["mission"] == "P5-GRH-V338C-STIELTJES-JACOBI"
    assert (json.dumps(data, indent=2, sort_keys=True) + "\n").encode() == a
    print("Two replays match the sealed receipt", flush=True)
    independent = run([sys.executable, "-B", HERE / "generate.py"], HERE, env).strip()
    print(independent, flush=True)
    return [independent, f"Replays 2/2 rational JSON {len(a)} bytes {sha256(a).hexdigest()}",
            *[f"{p.name} {digest(p)}" for p in sorted(HERE.glob("*.py"))]]


DRIVER = """import StieltjesJacobiHyperbolicity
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
    from replay import hermite, SCALE
    obj = json.loads((HERE/'inputs.json').read_text(), parse_float=reject_float)
    samples = [row[3] for row in obj['grid']+obj['extra']]
    assert len(samples)==258
    samples += [[int(x*SCALE) for x in hermite(d)] for d in range(13)]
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
    return ('Lean checkStieltjesPos twice, 186 survey + 72 extra + 13 Hermite + 4 rejection controls PASS '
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
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage grhstieltjes\n"
                                        "lean_lib StieltjesProof where\n  roots := #[" + roots + "]\n")
    decls, kinds = [], Counter()
    for mod in MODULES:
        path = HERE / (mod + ".lean")
        src = path.read_text()
        assert len(src.splitlines()) < 350 and not BAN.search(src), mod
        assert re.findall(r"(?m)^set_option.*$", src) == ["set_option autoImplicit false"]
        for kind, name in re.findall(r"(?m)^(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive)\s+([\w.]+)", src):
            decls.append(NS + name)
            kinds[kind] += 1
        shutil.copyfile(path, work / path.name)
    log = [run(["lean", "--version"], work, env).strip(), str(dict(kinds))]
    print(run(["lake", "build", "StieltjesProof", "--wfail"], work, env)[-500:], flush=True)
    log.append("Private lake build StieltjesProof --wfail PASS")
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
namespace ExactFlickerTheorem.Research.V338
#check @stieltjes_jacobi_charpoly_and_hyperbolicity
#check @checkStieltjesPos_sound
#check @hermite_verifier_agreement
#check @stieltjes_weyl_sign_preservation_of_bound
#check @jensen_of_weyl
#check @jensen_of_rational_read
#check @d6_to_d8_tschirnhaus_zero_gap_cover
#print FrontEnclosed
#print TailRow
#check @exp_negative_second_order
#check @v_pole_510510_ldlt_and_pole_witness_capstone
#print quadraticPolePass
#check @dipole510_exact
#check @three_fifths_weil_floor
#check @d5_to_d8_full_cover
end ExactFlickerTheorem.Research.V338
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
        env["TMPDIR"] = folder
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
    snapshot = subprocess.check_output(["bash", "hash_inputs.sh"], cwd=HERE, env=env)
    # Compare exactly the initial input set, including paths and original file hashes.
    # A new sibling lab can appear while the build runs. Record every added path.
    protected = set(gzip.decompress((HERE / "protected_paths.gz").read_bytes()).splitlines())
    rows = snapshot.splitlines(keepends=True)
    inputs = b"".join(row for row in rows if row[66:-1] in protected)
    extras = [row[66:-1].decode() for row in rows if row[66:-1] not in protected]
    assert len(inputs.splitlines()) == len(protected) == 2736
    log.append(f"{len(extras)} paths first seen after launch")
    log.extend(extras)
    current = sha256(inputs).hexdigest()
    assert current == (HERE / "protected_inputs.sha256").read_text().split()[0], current
    before = HERE / ".work/inputs.before"
    if before.exists():
        assert inputs == before.read_bytes()
    result = run(["sha256sum", "-c", "crystal_masters.sha256"], HERE, env)
    assert result.count(": OK") == 6
    log.extend([f"Protected file list unchanged {len(inputs.splitlines())} files {current}", result.strip()])
    (HERE / "kernel_audit.txt").write_text("\n".join(log) + "\n")
    print(log[-2], "6/6 unchanged masters", flush=True)


if __name__ == "__main__":
    main()

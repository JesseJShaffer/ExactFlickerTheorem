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
MODULES = ("TridiagonalJacobiCharpoly", "TridiagonalWeylPerturbation", "GRH19bUnconditionalAllDegreeClosure")
NS = "ExactFlickerTheorem.Research.V331."
BAN = re.compile(r"sorry|admit|omega|decide|lia|axiom|maxRecDepth|maxHeartbeats|override|unsafe|extern\b")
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
    assert a == b == (HERE / "receipt_jacobi.json").read_bytes()
    data = json.loads(a, parse_float=reject_float, parse_constant=reject_float)
    assert data["all_checks_ok"] and data["mission"] == "P5-GRH-JACOBI-DISCHARGE"
    assert (json.dumps(data, indent=2, sort_keys=True) + "\n").encode() == a
    print("Two replays match the sealed receipt", flush=True)
    independent = run([sys.executable, "-B", HERE / "independent.py"], HERE, env).strip()
    print(independent, flush=True)
    return [independent, f"Replays 2/2 integer interval JSON {len(a)} bytes {sha256(a).hexdigest()}",
            *[f"{p.name} {digest(p)}" for p in sorted(HERE.glob("*.py"))]]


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
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage grhjacobi\n"
                                        "lean_lib JacobiProof where\n  roots := #[" + roots + "]\n")
    decls, kinds = [], Counter()
    for mod in MODULES:
        path = HERE / (mod + ".lean")
        src = path.read_text()
        assert len(src.splitlines()) < 250 and not BAN.search(src), mod
        assert re.findall(r"(?m)^set_option.*$", src) == ["set_option autoImplicit false"]
        assert "ℝ" in src and "RiemannHypothesis.Research.V331Promos." in src
        for kind, name in re.findall(r"(?m)^(theorem|lemma|def|abbrev|structure|inductive)\s+([\w.]+)", src):
            decls.append(NS + name)
            kinds[kind] += 1
        shutil.copyfile(path, work / path.name)
    log = [run(["lean", "--version"], work, env).strip(), str(dict(kinds))]
    print(run(["lake", "build", "JacobiProof", "--wfail"], work, env)[-500:], flush=True)
    log.append("Private lake build JacobiProof --wfail PASS")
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
    # These are type checks on the compiled constants, without extra inputs or proof assumptions.
    targets = """open ExactFlickerTheorem.Research.V331
example : ∀ {d : ℕ}, 2 ≤ d → ∀ mode n, JacobiMatching mode d n :=
  fun {_} hd => jacobi_matching_unconditional hd
example : ∀ {d : ℕ}, 2 ≤ d → ∀ mode n, factStart mode d ≤ n →
    ∀ x, heval (d-1) x = 0 → x^2 < 4*(d:ℝ)-2 ∧ 0 < heval d x * factRead mode d n x :=
  fun {_} hd => v334_grh19b_unconditional_all_degree_closure hd
example (mode : Bool) (d n : ℕ) :
    ∃ P : Polynomial ℝ, P.natDegree = d ∧ (∀ x, P.eval x = factRead mode d n x) ∧
      ExactFlickerTheorem.RiemannHypothesis.ComplexBridge.SpectralPositivityAndSiegelGate.IsHyperbolicRealPoly P :=
  ⟨factPolynomial mode d n,(factPolynomial_hyperbolic mode d n).2.1,
    factPolynomial_eval mode d n,(factPolynomial_hyperbolic mode d n).2.2⟩
"""
    run(stdin, work, env, imports+targets)
    log.append("Exact public target checks PASS. All-n matching, all-degree closure and hyperbolicity.")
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
    log.extend(["EFT audit PASS 0 violations", "Private Crystal PASS 4/4 names, 3/3 grounded, 0 unused, 0 tombstones"])
    print("EFT + Crystal PASS. Comparing protected inputs", flush=True)
    snapshot = subprocess.check_output(["bash", "hash_inputs.sh"], cwd=HERE, env=env)
    # Compare exactly the initial input set, including paths and original file hashes.
    # A new sibling lab can appear while the build runs. Record every added path.
    protected = set(gzip.decompress((HERE / "protected_paths.gz").read_bytes()).splitlines())
    rows = snapshot.splitlines(keepends=True)
    inputs = b"".join(row for row in rows if row[66:-1] in protected)
    extras = [row[66:-1].decode() for row in rows if row[66:-1] not in protected]
    assert len(inputs.splitlines()) == len(protected) == 18649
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

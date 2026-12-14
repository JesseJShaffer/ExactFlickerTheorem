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
MODULES = ("GoldbachAlphaZeroCS", "GRH19bAllDegreeRolleSturm", "GRH19bTschirnhausD5ZeroGap",
           "DirectRHVPole30030AndWeilFactor")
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
    cmd = [sys.executable, "-B", HERE / "verify_v331_promos.py"]
    a, b = [subprocess.check_output(cmd, cwd=HERE, env=env) for _ in range(2)]
    assert a == b == (HERE / "receipt_v331_promos.json").read_bytes()
    data = json.loads(a, parse_float=reject_float, parse_constant=reject_float)
    assert data["all_checks_ok"] and data["mission"] == "P1-V331-PROMO"
    assert (json.dumps(data, indent=2, sort_keys=True) + "\n").encode() == a
    print("Two replays match the sealed receipt", flush=True)
    return [f"Replays 2/2 integer and fraction JSON {len(a)} bytes {sha256(a).hexdigest()}",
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
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage v331promos\n"
                                        "lean_lib Promos where\n  roots := #[" + roots + "]\n")
    decls, kinds = [], Counter()
    for mod in MODULES:
        path = HERE / (mod + ".lean")
        src = path.read_text()
        assert len(src.splitlines()) < 300 and not BAN.search(src), mod
        assert re.findall(r"(?m)^set_option.*$", src) == ["set_option autoImplicit false"]
        if mod == MODULES[0]:
            assert not re.search("ℝ|ℂ|Real|Complex|Classical|RiemannHypothesis", src)
        for kind, name in re.findall(r"(?m)^(theorem|lemma|def|abbrev|structure|inductive)\s+([\w.]+)", src):
            decls.append(NS + name)
            kinds[kind] += 1
        shutil.copyfile(path, work / path.name)
    log = [run(["lean", "--version"], work, env).strip(), str(dict(kinds))]
    print(run(["lake", "build", "Promos", "--wfail"], work, env)[-500:], flush=True)
    log.append("Private lake build Promos --wfail PASS")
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
    roots = ", ".join(chr(96)+NS+d for d in re.findall(r"(?m)^(?:def|theorem) (\w+)", (HERE/"GoldbachAlphaZeroCS.lean").read_text()))
    quarantine = run(stdin, work, env, ("""import GoldbachAlphaZeroCS
open Lean
run_elab do
  let env ← getEnv
  for nm in [@Real, @Complex, @Real.log] do
    if env.contains nm then throwError m!"unexpected dependency {nm}"
  for mn in env.header.moduleNames do
    if mn.getRoot == @RiemannHypothesis then
      if mn != @RiemannHypothesis.SingleSourceFlickerAndGaussBurau then throwError m!"unexpected module {mn}"
      logInfo m!"Inherited discrete production import {mn}"
  let mut todo : List Name := [""" + roots + """]
  let mut visited : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if visited.contains n then continue
    visited := visited.insert n
    if let some ci := env.find? n then
      if (@ExactFlickerTheorem.RiemannHypothesis).isPrefixOf n then
        throwError m!"RH proof edge {n}"
      todo := ci.getUsedConstantsAsSet.toList ++ todo
  logInfo m!"M1 traversed {visited.size} constants. Zero RH declaration dependencies."
""").replace("@", chr(96)))
    log += ["M1 transitive isolation PASS. No Real, Complex or Real.log. Zero direct RH imports.", quarantine.strip()]
    imports = "".join(f"import {mod}\n" for mod in MODULES)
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
    log.extend(["EFT audit PASS 0 violations", "Private Crystal PASS 3/3 names, 4/4 grounded, 0 unused, 0 tombstones"])
    print("EFT + Crystal PASS. Comparing protected inputs", flush=True)
    snapshot = subprocess.check_output(["bash", "hash_inputs.sh"], cwd=HERE, env=env)
    # Compare exactly the initial input set, including paths and original file hashes.
    # A new sibling lab can appear while the build runs. Record every added path.
    protected = set(gzip.decompress((HERE / "protected_paths.gz").read_bytes()).splitlines())
    rows = snapshot.splitlines(keepends=True)
    inputs = b"".join(row for row in rows if row[66:-1] in protected)
    extras = [row[66:-1].decode() for row in rows if row[66:-1] not in protected]
    assert len(inputs.splitlines()) == len(protected) == 18541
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

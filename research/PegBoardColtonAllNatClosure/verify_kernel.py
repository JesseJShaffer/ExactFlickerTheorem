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
MODULES = sorted((p.stem for p in HERE.glob("*.lean")), key=lambda m: (m != "ColtonFinitePrefix",m != "WheelBaseCases",m))
NS = "ExactFlickerTheorem.Research.PegBoard."
BAN = re.compile(r"\b(sorry|admit|omega|decide|native_decide|bv_decide|grind|lia|axiom|maxRecDepth|maxHeartbeats|override|unsafe|extern)\b")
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
    assert a == b == (HERE / "receipt_colton_closure.json").read_bytes()
    data = json.loads(a, parse_float=reject_float, parse_constant=reject_float)
    assert data["all_checks_ok"] and data["mission"] == "P6-PEGBOARD-V342-COLTON-ALL-NAT-CLOSURE"
    assert (json.dumps(data, indent=2, sort_keys=True) + "\n").encode() == a
    print("Two replays match the sealed receipt", flush=True)
    return [f"Replays 2/2 integer JSON {len(a)} bytes {sha256(a).hexdigest()}",
            *[f"{p.name} {digest(p)}" for p in sorted(HERE.glob("*.py"))]]


TYPES = """set_option autoImplicit false
open Lean in
run_cmd do
  let mods := (← getEnv).header.moduleNames
  if mods.any fun n => n.toString.contains "PrimeNumberTheorem" then
    throwError "Prime number theorem dependency"
  logInfo m!"{mods.size} transitive modules, no PrimeNumberTheorem module"
namespace ExactFlickerTheorem.Research.PegBoard
#check @colton_monotone_block_interval
#check @colton_prefix_1053070
#check @colton_tail_with_square_saving
#check @colton_unconditional_tail_from_one_million
#check @colton_conjecture_unconditional
#check @colton_divisor_form
example : ∀ n : ℕ, Nat.primeCounting n ≤ 2 * countRefactorableNat n :=
  colton_conjecture_unconditional
example : ∀ n : ℕ, Nat.primeCounting n ≤ 2 *
    ((Finset.Icc 1 n).filter fun k => 1 ≤ k ∧ k.divisors.card ∣ k).card :=
  colton_divisor_form
#check @wheel2310_chebyshev_psi_certified
#check @three_channel_disjoint_refactorable_lower
end ExactFlickerTheorem.Research.PegBoard
"""


def verify(work, env):
    dest = work / ".lake/build/lib/lean"
    dest.mkdir(parents=True, exist_ok=True)
    for root in [LIB / "build/lib/lean", *sorted((LIB / "packages").glob("*/.lake/build/lib/lean"))]:
        for src in root.iterdir():
            assert src.name.split(".")[0] not in MODULES
            link = dest / src.name
            if not link.exists() and not link.is_symlink():
                link.symlink_to(src)
    roots = ", ".join(chr(96) + m for m in MODULES)
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage pegboard\n"
                                        "lean_lib PegBoardProof where\n  roots := #[" + roots + "]\n")
    decls, kinds = [], Counter()
    for mod in MODULES:
        path = HERE / (mod + ".lean")
        src = path.read_text()
        assert len(src.splitlines()) < 900 and not BAN.search(src), mod
        assert re.findall(r"(?m)^set_option.*$", src) == ["set_option autoImplicit false"]
        nesting = ""
        for line in src.splitlines():
            if line == "namespace CoreTree":
                nesting = "CoreTree."
            if line == "end CoreTree":
                nesting = ""
            for kind, name in re.findall(r"(?m)^(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([\w.]+)", line):
                decls.append(NS + nesting + name)
                kinds[kind] += 1
        if not (work / path.name).exists() or digest(path) != digest(work / path.name):
            shutil.copyfile(path, work / path.name)
    log = [run(["lean", "--version"], work, env).strip(), str(dict(kinds))]
    print(run(["lake", "build", "PegBoardProof", "--wfail"], work, env)[-500:], flush=True)
    log.append("Private lake build PegBoardProof --wfail PASS")
    env = dict(env, LEAN_PATH=str(dest))
    def check(mod):
        file = work / (mod + ".lean")
        artifact = dest / (mod + ".olean")
        # Cache the expensive kernel replay only for identical source and artifact pairs.
        key = work / (mod + ".checked")
        pair = digest(file) + " " + digest(artifact)
        if not key.exists() or key.read_text() != pair:
            with ThreadPoolExecutor(max_workers=2) as pool:
                ck = pool.submit(run, ["leanchecker", mod], work, env)
                run(["lake", "env", "lean", "-D", "warningAsError=true", mod + ".lean"], work, env)
                ck.result()
            key.write_text(pair)
        assert artifact.is_file() and not artifact.is_symlink()
        assert digest(file) == digest(HERE / file.name)
        print(mod, "leanchecker PASS", flush=True)
        return (f"{mod} {len(file.read_text().splitlines())} lines  lake env lean -D warningAsError=true PASS  leanchecker PASS\n"
                f" source {digest(file)}\n olean {artifact.stat().st_size} bytes {digest(artifact)}")
    with ThreadPoolExecutor(max_workers=2) as pool:
        log.extend(pool.map(check, MODULES))
    stdin = ["lean", "-DwarningAsError=true", "--stdin"]
    imports = "".join(f"import {mod}\n" for mod in MODULES)

    signatures = run(stdin, work, env, imports+TYPES)
    log.append(signatures.strip())
    print(log[-2], flush=True)
    log.append("Expanded target type checks PASS")
    # Negative control, via stdin only. A broken logarithm certificate must fail.
    from make_prefix import proof
    control = ("import ColtonIntervalCover\nopen " + NS[:-1] +
               "\nexample : bandTest { interval29 with l := 0 } = true := " + proof + "\n")
    bad = subprocess.run(stdin, cwd=work, env=env, input=control, text=True,
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    assert bad.returncode != 0 and "(kernel) declaration type mismatch" in bad.stdout, bad.stdout
    log.append("Negative control PASS. Kernel rejected interval29 with l set to zero.")
    local = Path.home() / "Github/OtherRepos/formal-conjectures-Dec-13"
    target = local / "FormalConjectures/OEIS/111291.lean"
    predicate = local / "FormalConjecturesForMathlib/NumberTheory/Refactorable.lean"
    if target.is_file() and predicate.is_file():
        tidy = lambda path: " ".join(path.read_text().split())
        assert "theorem colton_conjecture : ∀ n : ℕ, Nat.primeCounting n ≤ 2 * countRefactorableNat n" in tidy(target)
        assert "def countRefactorableNat (m : ℕ) : ℕ := (Icc 1 m).filter IsRefactorable |>.card" in tidy(target)
        assert "def IsRefactorable (n : ℕ) : Prop := 1 ≤ n ∧ n.divisors.card ∣ n" in tidy(predicate)
        log += ["Read-only source comparison PASS. Neither external file is imported.",
                f"111291.lean {digest(target)}", f"Refactorable.lean {digest(predicate)}"]
    result = run(stdin, work, env, imports + "".join("#print axioms " + d + "\n" for d in decls))
    facts = re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", result)
    assert len(facts) == len(decls) and set(decls) == {n for n, _ in facts}, result
    assert len(set(decls)) == len(decls)
    for target in ("colton_conjecture_unconditional", "colton_unconditional_tail_from_one_million"):
        print(target, dict(facts)[NS+target], flush=True)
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
    if "--fresh-local" in sys.argv:
        with TemporaryDirectory(dir=base) as scratch:
            log = verify(Path(scratch), dict(env, TMPDIR=scratch))
    else:
        folder = base / "verify"
        folder.mkdir(exist_ok=True)
        log = verify(folder, dict(env, TMPDIR=str(folder)))
    if "--kernel-only" in sys.argv:
        (base / "kernel.log").write_text("\n".join(log)+"\n")
        return
    log.extend(replay(env))
    run([sys.executable, "-B", HERE / "audit_crystal.py"], HERE, env)
    env["TMPDIR"] = str(base)
    audit = json.loads(run([sys.executable, "-B", EFT / "Tracking/Build_Audits/audit_nff_research_lab.py",
                            ".", "--mode", "eft", "--require-receipt", "--json"], HERE, env))
    assert audit["passed"] and audit["violation_count"] == 0, audit
    (HERE / "eft_audit.txt").write_text(json.dumps(audit, indent=2, sort_keys=True) + "\n")
    log.extend(["EFT audit PASS 0 violations", "Private Crystal PASS full coverage, 0 unused, 0 tombstones"])
    print("EFT + Crystal PASS. Comparing master hashes", flush=True)
    c_report = json.loads((HERE / "crystal_audit.txt").read_text())
    launch = c_report["master_verification"]["crystal_masters.sha256"]["matching"]
    log.append(f"Since mission start {launch}/6 match. Changed {c_report['launch_exceptions']}.")
    log.append("Comparing against the separate start of the final seal.")
    result = run(["sha256sum", "-c", str(HERE / "crystal_before_seal.sha256")], EFT, env)
    assert result.count(": OK") == 6
    log.append(result.strip())
    (HERE / "kernel_audit.txt").write_text("\n".join(log) + "\n")
    print(f"{launch}/6 since launch, 6/6 unchanged during final seal", flush=True)


if __name__ == "__main__":
    main()

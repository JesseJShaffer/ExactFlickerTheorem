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
MODULES = ("Wheel210ChebyshevAndPartialSum", "Erdos1141MertensThird", "Oeis111291ColtonAsymptoticAndTail", "Erdos413BigOmegaBarrier100k")
NS = "ExactFlickerTheorem.Research.PegBoard."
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
    assert a == b == (HERE / "receipt_pegboard.json").read_bytes()
    data = json.loads(a, parse_float=reject_float, parse_constant=reject_float)
    assert data["all_checks_ok"] and data["mission"] == "P6-PEGBOARD-V341-COLTON-MERTENS-BARRIER"
    assert (json.dumps(data, indent=2, sort_keys=True) + "\n").encode() == a
    print("Two replays match the sealed receipt", flush=True)
    return [f"Replays 2/2 integer JSON {len(a)} bytes {sha256(a).hexdigest()}",
            *[f"{p.name} {digest(p)}" for p in sorted(HERE.glob("*.py"))]]


BARRIER_CHECK = """import Erdos413BigOmegaBarrier100k
open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let bad := mods.filter fun n => ((n.toString.splitOn ".").any fun x =>
    ["Real", "Complex", "ENNReal", "NNReal", "RealVectorSpace"].contains x)
  if env.contains `Real || env.contains `Complex || !bad.isEmpty then
    throwError "Real or complex dependency in the natural-number module"
  logInfo m!"Barrier isolation PASS. {mods.size} transitive modules. Real false, Complex false."
"""
TYPES = """set_option autoImplicit false
open Lean in
run_cmd do
  let mods := (← getEnv).header.moduleNames
  if mods.any fun n => n.toString.contains "PrimeNumberTheorem" then
    throwError "Prime number theorem dependency"
  logInfo m!"{mods.size} transitive modules, no PrimeNumberTheorem module"
namespace ExactFlickerTheorem.Research.PegBoard
example (n : ℕ) (hn : 3 ≤ n) : 1 / (3 * Real.log n) ≤
    ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ)) :=
  erdos_1141_mertens_third n hn
example : ∀ᶠ x in Filter.atTop, (countRefactorable x : ℝ) ≥ x / (2 * Real.log x) :=
  oeis_111291_conjecture
example : IsGreatest {n : ℕ | n < 10^5 ∧ ∀ m < n,
    (m:ℝ) + (ArithmeticFunction.cardFactors m : ℝ) ≤ n} 99840 :=
  erdos_413_bigOmega_largest_barrier_lt_100k
#check @wheel210_chebyshev_psi_bounds
#check @primeCounting_bounds
#check @elementary_mertens_recip_prime_sum_lower
#check @abel_reciprocal_tail
#check @elementary_recip_prime_sum_upper
#check @erdos_1141_mertens_third
#check @two_band_lower
#check @count_refactorable_read
#check @oeis_111291_conjecture
#check @colton_tail_of_disjoint_cores_and_bases
#check @colton_eventual
#print bankLimit
#print coltonCutoff
#check @colton_conjecture
#check @barrier_cast_iff
#check @erdos_413_bigOmega_largest_barrier_lt_100k_nat
#check @erdos_413_bigOmega_largest_barrier_lt_100k
end ExactFlickerTheorem.Research.PegBoard
"""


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
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage pegboard\n"
                                        "lean_lib PegBoardProof where\n  roots := #[" + roots + "]\n")
    decls, kinds = [], Counter()
    for mod in MODULES:
        path = HERE / (mod + ".lean")
        src = path.read_text()
        assert len(src.splitlines()) < 300 and not BAN.search(src), mod
        assert re.findall(r"(?m)^set_option.*$", src) == ["set_option autoImplicit false"]
        for kind, name in re.findall(r"(?m)^(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([\w.]+)", src):
            decls.append(NS + name)
            kinds[kind] += 1
        shutil.copyfile(path, work / path.name)
    log = [run(["lean", "--version"], work, env).strip(), str(dict(kinds))]
    print(run(["lake", "build", "PegBoardProof", "--wfail"], work, env)[-500:], flush=True)
    log.append("Private lake build PegBoardProof --wfail PASS")
    env = dict(env, LEAN_PATH=str(dest))
    def check(mod):
        run(["lake", "env", "lean", "-D", "warningAsError=true", mod + ".lean"], work, env)
        run(["leanchecker", mod], work, env)
        file = work / (mod + ".lean")
        artifact = dest / (mod + ".olean")
        assert artifact.is_file() and not artifact.is_symlink()
        assert digest(file) == digest(HERE / file.name)
        print(mod, "leanchecker PASS", flush=True)
        return (f"{mod} {len(file.read_text().splitlines())} lines  lake env lean -D warningAsError=true PASS  leanchecker PASS\n"
                f" source {digest(file)}\n olean {artifact.stat().st_size} bytes {digest(artifact)}")
    with ThreadPoolExecutor(max_workers=2) as pool:
        log.extend(pool.map(check, MODULES))
    stdin = ["lean", "-DwarningAsError=true", "--stdin"]
    imports = "".join(f"import {mod}\n" for mod in MODULES)
    log.append(run(stdin, work, env, BARRIER_CHECK).strip())
    signatures = run(stdin, work, env, imports+TYPES)
    log.append(signatures.strip())
    print(log[-2], flush=True)
    log.append("Expanded target type checks PASS")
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
    log.extend(["EFT audit PASS 0 violations", "Private Crystal PASS 8/8 names, 4/4 grounded, 0 unused, 0 tombstones"])
    print("EFT + Crystal PASS. Comparing master hashes", flush=True)
    result = run(["sha256sum", "-c", str(HERE / "crystal_masters.sha256")], EFT, env)
    assert result.count(": OK") == 6
    log.append(result.strip())
    (HERE / "kernel_audit.txt").write_text("\n".join(log) + "\n")
    print("6/6 unchanged masters", flush=True)


if __name__ == "__main__":
    main()

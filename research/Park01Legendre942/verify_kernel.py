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
MODULES = [
    "Park01SymmetricPrimeBridgeAndMod24Lock",
    "Park01ErdosPowerfulFilters",
    "LegendreShellPowerfulAndGeodeBridge",
    "Erdos942LegendreShellLimsup"
]
NS = "ExactFlickerTheorem.Research.Park01Legendre942."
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
    cmd = [sys.executable, "-B", HERE / "verify_park01_legendre942.py"]
    a, b = [subprocess.check_output(cmd, cwd=HERE, env=env) for _ in range(2)]
    assert a == b == (HERE / "receipt_park01_legendre942.json").read_bytes()
    data = json.loads(a, parse_float=reject_float, parse_constant=reject_float)
    assert data["all_checks_ok"] and data["mission"] == "P6-PARK01-LEGENDRE-942"
    assert (json.dumps(data, indent=2, sort_keys=True) + "\n").encode() == a
    print("Two replays match the sealed receipt", flush=True)
    return [f"Replays 2/2 integer JSON {len(a)} bytes {sha256(a).hexdigest()}",
            *[f"{p.name} {digest(p)}" for p in sorted(HERE.glob("*.py"))]]


TYPES = """set_option autoImplicit false
namespace ExactFlickerTheorem.Research.Park01Legendre942
#check @park01_symmetric_prime_bridge_mod24
#check @erdos_364_936_938_nesting_doll_filters
#check @legendre_shell_powerful_partition_and_bonf4_bridge
#check @erdos_942_variants_limsup
#check @powerful_iff_fifth_axis
#check @squarefree_cube_mod24_iff
#check @bonf4_trough_iff
#check @eight_at_17329
#check @arbitrarily_late_shells
#check @dirichlet_simultaneous_cube_shell
#check @erdos942H_eq_one_add_cube_shells
#check @erdos_364_mod36_classes
#check @erdos_938_odd_step_ap3_lock
#check @erdos_936_mersenne_and_fermat_locks
#check @ExactFlickerTheorem.Research.LegendreM7.shield_uniform_relay
example :
    Filter.atTop.limsup (((fun (n : ℕ) ↦ (n : ℕ∞)) ∘
      (fun n : ℕ => ((Finset.Ico (n ^ 2) ((n + 1) ^ 2)).filter
        (fun x => ∀ p ∈ x.primeFactors, p ^ 2 ∣ x)).card))) = ⊤ :=
  erdos_942_variants_limsup
end ExactFlickerTheorem.Research.Park01Legendre942
"""

ENV = """open Lean in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let leaks := mods.filter fun m => (`Mathlib.Data.Real).isPrefixOf m ||
    (`Mathlib.Data.Complex).isPrefixOf m || (`Mathlib.Analysis.Real).isPrefixOf m ||
    (`Mathlib.Analysis.Complex).isPrefixOf m
  if mods.any fun n => n.toString.contains "PrimeNumberTheorem" then
    throwError "PNT import"
  if env.contains `Complex then
    throwError "Complex import"
  if %DISCRETE% && (env.contains `Real || env.contains `Complex || !leaks.isEmpty) then
    throwError m!"transitive quarantine leak {leaks}"
  logInfo m!"{mods.size} transitive imports, Real={env.contains `Real} Complex={env.contains `Complex} real/complex modules={leaks.size}, no PNT module"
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
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage park01\n"
                                        "lean_lib ParkProof where\n  roots := #[" + roots + "]\n")
    decls, kinds = [], Counter()
    for mod in MODULES:
        path = HERE / (mod + ".lean")
        src = path.read_text()
        assert len(src.splitlines()) < 900 and not BAN.search(src), mod
        assert re.findall(r"(?m)^set_option.*$", src) == ["set_option autoImplicit false"]
        for line in src.splitlines():
            for kind, name in re.findall(r"(?m)^(?:noncomputable )?(theorem|lemma|def|abbrev|structure|inductive|instance)\s+([\w.]+)", line):
                decls.append(NS + name)
                kinds[kind] += 1
        if not (work / path.name).exists() or digest(path) != digest(work / path.name):
            shutil.copyfile(path, work / path.name)
    log = [run(["lean", "--version"], work, env).strip(), str(dict(kinds))]
    print(run(["lake", "build", "ParkProof", "--wfail"], work, env)[-500:], flush=True)
    log.append("Private lake build ParkProof --wfail PASS")
    env = dict(env, LEAN_PATH=str(dest))
    def check(mod):
        file = work / (mod + ".lean")
        artifact = dest / (mod + ".olean")
        with ThreadPoolExecutor(max_workers=2) as pool:
            ck = pool.submit(run, ["leanchecker", mod], work, env)
            run(["lake", "env", "lean", "-D", "warningAsError=true", mod + ".lean"], work, env)
            ck.result()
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
    log.append("Expanded target type check PASS")
    for mod in MODULES:
        src = f"import {mod}\n" + ENV.replace("%DISCRETE%", str(mod != MODULES[-1]).lower())
        log.append(mod + " " + run(stdin, work, env, src).strip())
        print(log[-1], flush=True)
    local = Path.home() / "Github/OtherRepos/formal-conjectures-Dec-13"
    target = local / "FormalConjectures/ErdosProblems/942.lean"
    predicate = local / "FormalConjecturesForMathlib/Data/Nat/Full.lean"
    if target.is_file() and predicate.is_file():
        tidy = lambda path: "".join(path.read_text().split())
        assert "theoremerdos_942.variants.limsup:atTop.limsup(((fun(n:ℕ)↦(n:ℕ∞))∘erdos_942.h))=⊤" in tidy(target)
        assert "deferdos_942.h(n:ℕ):ℕ:=((Finset.Ico(n^2)((n+1)^2)).filterPowerful).card" in tidy(target)
        assert "defFull(k:ℕ)(n:ℕ):Prop:=∀p∈n.primeFactors,p^k∣n" in tidy(predicate)
        assert "abbrevPowerful:ℕ→Prop:=(2).Full" in tidy(predicate)
        log += ["Read-only source comparison PASS. Neither external file is imported.",
                f"942.lean {digest(target)}", f"Full.lean {digest(predicate)}"]
    else:
        log.append("Local FormalConjectures checkout absent. Only expanded Lean type checked.")
    result = run(stdin, work, env, imports + "".join("#print axioms " + d + "\n" for d in decls))
    facts = re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", result)
    assert len(facts) == len(decls) and set(decls) == {n for n, _ in facts}, result
    assert len(set(decls)) == len(decls)
    for target in ("park01_symmetric_prime_bridge_mod24", "erdos_364_936_938_nesting_doll_filters",
                   "legendre_shell_powerful_partition_and_bonf4_bridge", "erdos_942_variants_limsup"):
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
    with TemporaryDirectory(dir=base) as scratch:
        log = verify(Path(scratch), dict(env, TMPDIR=scratch))
    env["TMPDIR"] = str(base)
    log.extend(replay(env))
    run([sys.executable, "-B", HERE / "audit_crystal.py"], HERE, env)
    audit = json.loads(run([sys.executable, "-B", EFT / "Tracking/Build_Audits/audit_nff_research_lab.py",
                            ".", "--mode", "eft", "--require-receipt", "--json"], HERE, env))
    assert audit["passed"] and audit["violation_count"] == 0, audit
    (HERE / "eft_audit.txt").write_text(json.dumps(audit, indent=2, sort_keys=True) + "\n")
    log.extend(["EFT audit PASS 0 violations", "Private Crystal PASS full coverage, 0 unused, 0 tombstones"])
    print("EFT + Crystal PASS. Comparing master hashes", flush=True)
    c_report = json.loads((HERE / "crystal_audit.txt").read_text())
    launch = c_report["master_verification"]["crystal_masters.sha256"]["matching"]
    log.append(f"Since mission start {launch}/6 match. Changed {c_report['launch_exceptions']}.")
    assert launch == 6
    log.append("Comparing against the recorded closing hashes.")
    result = run(["sha256sum", "-c", str(HERE / "crystal_final.sha256")], EFT, env)
    assert result.count(": OK") == 6
    log.append(result.strip())
    (HERE / "kernel_audit.txt").write_text("\n".join(log) + "\n")
    print(f"{launch}/6 since launch, 6/6 unchanged during final seal", flush=True)


if __name__ == "__main__":
    main()

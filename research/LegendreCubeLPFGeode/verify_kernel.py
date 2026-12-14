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
MODULES = ("StrictCubeHeadAdmissibility", "TransposedSingleQuotientLPF", "Gem07cEvenGeodeMajorant")
NS = "ExactFlickerTheorem.Research.LegendreCubeLPFGeode."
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
    assert a == b == (HERE / "receipt_geode.json").read_bytes()
    data = json.loads(a, parse_float=reject_float, parse_constant=reject_float)
    assert data["all_checks_ok"] and data["mission"] == "P4-LEG-V336C-CUBE-LPF-GEODE"
    assert (json.dumps(data, indent=2, sort_keys=True) + "\n").encode() == a
    print("Two replays match the sealed receipt", flush=True)
    independent = run([sys.executable, "-B", HERE / "independent.py"], HERE, env).strip()
    print(independent, flush=True)
    return [independent, f"Replays 2/2 rational JSON {len(a)} bytes {sha256(a).hexdigest()}",
            *[f"{p.name} {digest(p)}" for p in sorted([*HERE.glob("*.py"), HERE / "placed_replay.cpp"])]]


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
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage legcube\n"
                                        "lean_lib LegendreProof where\n  roots := #[" + roots + "]\n")
    decls, kinds = [], Counter()
    for mod in MODULES:
        path = HERE / (mod + ".lean")
        src = path.read_text()
        assert len(src.splitlines()) < 250 and not BAN.search(src), mod
        assert re.findall(r"(?m)^set_option.*$", src) == ["set_option autoImplicit false"]
        assert not re.search("ℝ|ℂ|Real|Complex|Classical", src)
        for kind, name in re.findall(r"(?m)^(theorem|lemma|def|abbrev|structure|inductive)\s+([\w.]+)", src):
            decls.append(NS + name)
            kinds[kind] += 1
        shutil.copyfile(path, work / path.name)
    log = [run(["lean", "--version"], work, env).strip(), str(dict(kinds))]
    print(run(["lake", "build", "LegendreProof", "--wfail"], work, env)[-500:], flush=True)
    log.append("Private lake build LegendreProof --wfail PASS")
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
    for mod in MODULES:
        isolation = run(stdin, work, env, ("import " + mod + """
open Lean
run_elab do
  let env ← getEnv
  for nm in [@Real, @Complex, @Real.log] do
    if env.contains nm then throwError m!"unexpected dependency {nm}"
  for mn in env.header.moduleNames do
    if mn.toString.contains "Real" || mn.toString.contains "Complex" then
      throwError m!"unexpected module {mn}"
  logInfo m!"Checked {env.header.moduleNames.size} modules without Real, Complex or Real.log."
""").replace("@", chr(96)))
        log.append(mod + " transitive isolation PASS. " + isolation.strip())
    imports = "".join(f"import {mod}\n" for mod in MODULES)
    # These are type checks on the compiled constants, without extra inputs or proof assumptions.
    targets = """set_option autoImplicit false
namespace ExactFlickerTheorem.Research.LegendreCubeLPFGeode
open Finset FirstWave LegendreM7 Topologies.Domains.ExactExponentDomains_PrimeEx
open Goldbach.Research.PairedContinuation.GoldbachExtremisSliverZone2AndClampedOverlapBridge
open LimitsAndBounds.LPFownershipRules
open LimitsAndBounds.PrimeGaps.PromotedConditionalResidualAndAllDegreeBonferroniBridge
variable {W t h p q u z y : ℕ}
example (hc : (t+h)*W-1 < (z+1)*(y+1)^3) (hp : p ∈ trimmedSources W t h q z y)
    (hu : u ∈ wideLeaks W t h p y) :
    bigOmega u = 2 ∧ u.minFac.Prime ∧ (lpfCofactor u).Prime ∧ y < u.minFac ∧
    u.minFac ≤ lpfCofactor u ∧ u = u.minFac * lpfCofactor u ∧
    ∀ i j : ℕ, i.Prime → j.Prime → i ≤ j → u = i*j →
      i = u.minFac ∧ j = lpfCofactor u :=
  strict_cube_head_admissible_and_pure_omega2 hc hp hu
example (U z : ℕ) :
    let y := Nat.sqrt (2*z)
    Nat.sqrt (icbrtNat U) = iroot6 U ∧
    ((y+1)^2 ≤ 2*(z+1) ↔ y < Nat.sqrt (2*(z+1))) ∧
    ((y+1)^2 ≤ 2*(z+1) → ∀ p > z,
      p * max (2*p) ((y+1)^2) ≤ U ↔ p*(2*p) ≤ U) ∧
    (∀ p, U < p*(y+1)^3 ↔ U/(y+1)^3 < p) :=
  sqrt_icbrt_eq_sixth_root_and_wide_gate_threshold U z
example (hw : 0 < W) (ht : 1 ≤ t) (base : ∀ d : ℕ, d.Prime → d ∣ W → d ≤ y)
    (hc : (t+h)*W-1 < (z+1)*(y+1)^3) :
    shieldSpill W t h q z y =
      ∑ a ∈ aShell W t h z y, ∑ p ∈ pShell W t h q z y a,
        ((unitB W t h p a).filter Nat.Prime).card :=
  shieldSpill_eq_transposed_lpf_a_shell_of_cube_head hw ht base hc
example (hw : 0 < W) (ht : 1 ≤ t) (base : ∀ d : ℕ, d.Prime → d ∣ W → d ≤ y)
    (hc : (t+h)*W-1 < (z+1)*(y+1)^3) (p₀ m : ℕ) :
    (shieldSpill W t h q z y : ℤ) ≤
      ∑ v ∈ Cap2Set W t h q z y, bonfPoly (2*m) (midBankOmega p₀ y v.2.2) :=
  shieldSpill_le_gem07c_even_geode_unit_b_majorant hw ht base hc p₀ m
#check @shield_pass_of_geode_majorant_lt_blockPure
#check @LegendreM7.shield_uniform_relay
#print LegendreM7.shield_uniform_relay
#print axioms LegendreM7.shield_uniform_relay
"""
    localcheck = """end ExactFlickerTheorem.Research.LegendreCubeLPFGeode
open Lean
run_elab do
  let env ← getEnv
  let mods : List Name := [MODULE_LIST]
  let mut count : Nat := 0
  for (nm,c) in env.constants.toList do
    let some j := env.getModuleIdxFor? nm | continue
    unless mods.contains env.header.moduleNames[j.toNat]! do continue
    count := count+1
    for v in c.getUsedConstantsAsSet do
      if (ASTClassical).isPrefixOf v then throwError m!"direct call {nm} -> {v}"
  if count == 0 then throwError "empty check"
  logInfo m!"Direct logic audit PASS {count} declarations including generated constants"
""".replace('ASTClassical',chr(96)+'Classical').replace('MODULE_LIST',roots)
    log.append(run(stdin, work, env, imports+targets+localcheck).strip())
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
    log.extend(["EFT audit PASS 0 violations", "Private Crystal PASS 4/4 names, 3/3 grounded, 0 unused, 0 tombstones"])
    print("EFT + Crystal PASS. Comparing protected inputs", flush=True)
    snapshot = subprocess.check_output(["bash", "hash_inputs.sh"], cwd=HERE, env=env)
    # Compare exactly the initial input set, including paths and original file hashes.
    # A new sibling lab can appear while the build runs. Record every added path.
    protected = set(gzip.decompress((HERE / "protected_paths.gz").read_bytes()).splitlines())
    rows = snapshot.splitlines(keepends=True)
    inputs = b"".join(row for row in rows if row[66:-1] in protected)
    extras = [row[66:-1].decode() for row in rows if row[66:-1] not in protected]
    assert len(inputs.splitlines()) == len(protected) == 2726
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

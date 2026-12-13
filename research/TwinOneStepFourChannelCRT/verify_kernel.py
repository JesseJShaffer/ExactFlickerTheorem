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
MODULES = ("OldMeanFourChannelIdentity", "Lifted163ChannelMultiplicity", "GammaNatOneStepAndZoneSDecay")
NS = "ExactFlickerTheorem.Research.TwinOneStepFourChannelCRT."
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
    assert a == b == (HERE / "receipt_onestep.json").read_bytes()
    data = json.loads(a, parse_float=reject_float, parse_constant=reject_float)
    assert data["all_checks_ok"] and data["mission"] == "P4-TP-V337B-ONESTEP-CRT"
    assert (json.dumps(data, indent=2, sort_keys=True) + "\n").encode() == a
    print("Two replays match the sealed receipt", flush=True)
    independent = run([sys.executable, "-B", HERE / "independent.py"], HERE, env).strip()
    print(independent, flush=True)
    return [independent, f"Replays 2/2 rational JSON {len(a)} bytes {sha256(a).hexdigest()}",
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
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage tpchannel\n"
                                        "lean_lib OneStepProof where\n  roots := #[" + roots + "]\n")
    decls, kinds = [], Counter()
    for mod in MODULES:
        path = HERE / (mod + ".lean")
        src = path.read_text()
        assert len(src.splitlines()) < 260 and not BAN.search(src), mod
        assert re.findall(r"(?m)^set_option.*$", src) == ["set_option autoImplicit false"]
        assert not re.search("ℝ|ℂ|Real|Complex|Classical|ZMod", src)
        for kind, name in re.findall(r"(?m)^(theorem|lemma|def|abbrev|structure|inductive)\s+([\w.]+)", src):
            decls.append(NS + name)
            kinds[kind] += 1
        shutil.copyfile(path, work / path.name)
    log = [run(["lean", "--version"], work, env).strip(), str(dict(kinds))]
    print(run(["lake", "build", "OneStepProof", "--wfail"], work, env)[-500:], flush=True)
    log.append("Private lake build OneStepProof --wfail PASS")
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
namespace ExactFlickerTheorem.Research.TwinOneStepFourChannelCRT
open Finset TwinInductiveFqFloor TwinWakeAndBitmapRuns
#check @gapCov_eq_four_channel_old_mean_sub_mean_shift
#check @crt_lift_ch0_exact_multiplicity_and_resonance_excess
#check @oneStep_of_four_channel_crt_and_gamma_nat
#check @zoneS_island_three_factor_ratio_identity
#check @four_channel_twin_transfer
#check @oneStep_of_strict_channel_margin
#check @payment_requires_tail_control
#check @inductive_step
#check @pass_of_inductive_transfer
#check @twin_of_inductive_transfer
#print OneStep
#print Transfer
#print twin_of_inductive_transfer
#print axioms twin_of_inductive_transfer
example {X Y : GapCycle} (l : ℚ) (ch : ℕ → Fin 4) :
    gapCov Y l = oldChannelCov Y X l ch 0 + oldChannelCov Y X l ch 1 +
      oldChannelCov Y X l ch 2 + oldChannelCov Y X l ch 3 -
      (meanGain Y l - meanGain X l)^2 :=
  gapCov_eq_four_channel_old_mean_sub_mean_shift X Y l ch
example {W p : ℕ} (hp : p.Prime) (h7 : 7 ≤ p) (hc : W.Coprime p) (k x y : ℕ) :
    (unchanged W p k x y).card = p-6 + resonanceExcess W p k x y ∧
    0 ≤ resonanceExcess W p k x y ∧ resonanceExcess W p k x y ≤ 4 ∧
    (¬ resonant p x → ¬ resonant p y → ¬ resonant p (x+y) →
      resonanceExcess W p k x y = 0) :=
  crt_lift_ch0_exact_multiplicity_and_resonance_excess hp h7 hc k x y
open TwinPrimes.Research.TwinQuasiHarmonicAndMod210AutomatonExtinctionBridge
example {X Y : GapCycle} {l β a b r : ℚ} {p u v : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (ch : ℕ → Fin 4) (hu : 0 < u) (hv : 0 < v) (hs : u+v < twinArcA p)
    (hr : 0 < r) (hr1 : r < 1) (ha : 0 < a) (hb : 0 < b)
    (sink : oldChannelCov Y X l ch 2 + oldChannelCov Y X l ch 3 ≤
      (meanGain Y l - meanGain X l)^2)
    (contract : (oldChannelCov Y X l ch 0 - (1-2/(p:ℚ))^2 * gapCov X l) +
      oldChannelCov Y X l ch 1 - zoneRPos Y l p ≤
        energy Y l * (a * (finiteF p p r / (1-r^p)) + b * shortCov p u v))
    (pay : zoneRPos Y l p + (1-2/(p:ℚ))^2 * (β * energy X l) ≤ β * energy Y l +
      energy Y l * (a * floorMass p r + b * (4/(p-2:ℚ)^2))) : OneStep X Y p l β :=
  oneStep_of_four_channel_crt_and_gamma_nat hp h5 ch hu hv hs hr hr1 ha hb sink contract pay
example {A B C D ΔX ΔY : ℚ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C) (hd : 0 < D) (hx : ΔX ≠ 0) :
    ((ΔY+C*D)/(C*D) - 1) / ((ΔX+A*B)/(A*B) - 1) = ΔY / ΔX * ((A*B)/(C*D)) :=
  zoneS_island_three_factor_ratio_identity ha hb hc hd hx
"""
    localcheck = """end ExactFlickerTheorem.Research.TwinOneStepFourChannelCRT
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
    assert len(inputs.splitlines()) == len(protected) == 2731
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

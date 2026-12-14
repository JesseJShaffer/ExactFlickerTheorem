"""Private strict closure build and separate stock import comparison. The production checkout and Crystal masters stay read-only."""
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
MODULES = ("UnconditionalMergeSuperadditivityGrowth",
           "Lifted163Ch2Ch3ResonanceLocks",
           "Ch0BulkAndCh1ThreeGapIdentity",
           "PureRatZoneRExpMarkovTail")
NS = "ExactFlickerTheorem.Research.TwinGrowthAndResonanceLocks."
BAN = re.compile(r"\b(sorry|admit|omega|decide|native_decide|bv_decide|lia|axiom|grind|maxRecDepth|maxHeartbeats|override|unsafe|extern)\b")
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
    assert a == b == (HERE / "receipt_growth.json").read_bytes()
    data = json.loads(a, parse_float=reject_float, parse_constant=reject_float)
    assert data["all_checks_ok"] and data["mission"] == "P4-TP-V344B-GROWTH-AND-RESONANCE-LOCKS"
    assert (json.dumps(data, indent=2, sort_keys=True) + "\n").encode() == a
    print("Two replays match the sealed receipt", flush=True)
    return [f"centers.cpp {digest(HERE / 'centers.cpp')}", f"Replays 2/2 rational JSON {len(a)} bytes {sha256(a).hexdigest()}",
            *[f"{p.name} {digest(p)}" for p in sorted(HERE.glob("*.py"))]]


def isolated_sources(work):
    """Rebuild the complete twin chain. Remove unrelated branches at the Goldbach junction."""
    junction = EFT / "Goldbach/Research/PairedContinuation"
    gamma = junction / "SeventeenVersionPn1AndResidueExtractionBridge.lean"
    bridge = junction / "ZeroDiscoveryGoldbach4WOverlapAndFLogPLogIntegerSandwichBridge.lean"
    layers = [gamma,bridge,EFT/"Goldbach/Research/FLogCurves/RulerCuts.lean",
              EFT/"Goldbach/Research/FLogCurves/StageRulers.lean"]
    for folder in ("WakeBitmap","InductiveFq","OneStepCRT"):
        layers += sorted((EFT / "TwinPrimes/Research" / folder).glob("*.lean"))
    assert len(layers) == 14
    trace = []
    names = []
    for path in layers:
        src = path.read_text()
        if path == gamma:
            # Keep the upstream definition verbatim, with no downstream assertions or stubs.
            line, = [l for l in src.splitlines() if l.startswith("def factorialAnchorGamma ")]
            ns, = [l.split()[1] for l in src.splitlines() if l.startswith("namespace ")]
            src = f"""module
public import FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
set_option autoImplicit false
namespace {ns}
@[expose] public section
open ExactFlickerTheorem.FlickerWaveform.FactorialPrimorial_Anchor_Lighthouse
{line}
end
end {ns}
"""
        if path == bridge:
            unused = "public import Goldbach.Research.PairedContinuation.OMCReconciliationViewAndModularFiberAcyclicityBridge\n"
            assert src.count(unused) == 1
            src = src.replace(unused, "")
        loc = path.relative_to(EFT)
        f = work / loc
        f.parent.mkdir(exist_ok=True,parents=True)
        f.write_text(src)
        assert len(src.splitlines()) < 900
        if path not in (gamma,bridge):
            assert f.read_bytes() == path.read_bytes()
        trace.append(f"{loc} {digest(path)} {digest(f)}")
        names.append(".".join(loc.with_suffix("").parts))
    return names, trace


def link_inputs(dest, fresh, strict):
    # Never traverse a symlink to create a build target.
    def mirror(base, local, keys):
        for f in base.iterdir():
            name = f.name.split(".")[0]
            if strict and name == "RiemannHypothesis":
                continue
            to = local / f.name
            if to.exists() or to.is_symlink():
                continue
            sub = [k[1:] for k in keys if k[0] == name]
            if not sub:
                to.symlink_to(f)
            elif f.is_dir() and all(sub):
                to.mkdir()
                mirror(f,to,sub)
    for root in [LIB / "build/lib/lean", *sorted((LIB / "packages").glob("*/.lake/build/lib/lean"))]:
        mirror(root,dest,[m.split(".") for m in fresh])


def verify(work, env, strict):
    dest = work / ".lake/build/lib/lean"
    dest.mkdir(parents=True)
    others, trace = isolated_sources(work) if strict else ([],[])
    link_inputs(dest,others+list(MODULES),strict)
    roots = ", ".join(chr(96) + m for m in MODULES)
    build_roots = ", ".join([roots]+[chr(96)+m for m in others])
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage tpchannel\n"
                                        "lean_lib GrowthProof where\n  roots := #[" + build_roots + "]\n")
    decls, kinds = [], Counter()
    for mod in MODULES:
        path = HERE / (mod + ".lean")
        src = path.read_text()
        assert len(src.splitlines()) < (300 if mod in (MODULES[0], MODULES[3]) else 350) and not BAN.search(src), mod
        assert re.findall(r"(?m)^set_option.*$", src) == ["set_option autoImplicit false"]
        assert not re.search("ℝ|ℂ|Real|Complex|Classical|ZMod|RiemannHypothesis", src)
        for kind, name in re.findall(r"(?m)^(theorem|lemma|def|abbrev|structure|inductive)\s+([\w.]+)", src):
            decls.append(NS + name)
            kinds[kind] += 1
        shutil.copyfile(path, work / path.name)
    assert len(decls)==60
    log = [run(["lean", "--version"], work, env).strip(), str(dict(kinds))]
    print(run(["lake", "build", "GrowthProof", "--wfail"], work, env)[-500:], flush=True)
    log.append("Private lake build GrowthProof --wfail PASS")
    env = dict(env, LEAN_PATH=str(dest))
    for mod in others:
        file = dest / (mod.replace(".","/") + ".olean")
        assert file.is_file() and file.resolve().is_relative_to(dest)
    if strict:
        (HERE / "import_provenance.txt").write_text("Source path, stock SHA-256, isolated SHA-256\n"+"\n".join(trace)+"\n")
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
    for mod in MODULES if strict else ():
        isolation = run(stdin, work, env, ("import " + mod + """
open Lean
run_elab do
  let env ← getEnv
  for nm in [@Real, @Complex, @Real.log] do
    if env.contains nm then throwError m!"unexpected dependency {nm}"
  for mn in env.header.moduleNames do
    if mn.toString.contains "Real" || mn.toString.contains "Complex" ||
        mn.toString.contains "RiemannHypothesis" then
      throwError m!"unexpected module {mn}"
  logInfo m!"Checked {env.header.moduleNames.size} modules without Real, Complex, Real.log or RiemannHypothesis."
""").replace("@", chr(96)))
        log.append(mod + " transitive isolation PASS. " + isolation.strip())
    if not strict:
        # Report the production module graph separately. The strict build above
        # loads no RH modules, even the discrete one present in stock artifacts.
        production = run(stdin, work, env, "".join(f"import {m}\n" for m in MODULES) + """
open Lean
run_elab do
  let env ← getEnv
  for nm in [`Real, `Complex, `Real.log] do
    if env.contains nm then throwError m!"unexpected dependency {nm}"
  for mn in env.header.moduleNames do
    if mn.toString.contains "Real" || mn.toString.contains "Complex" then
      throwError m!"unexpected module {mn}"
    if mn.toString.contains "RiemannHypothesis" then logInfo m!"{mn}"
""")
        log.append("Production RH module paths (stock comparison only): " + (production.strip() or "none"))
    imports = "".join(f"import {mod}\n" for mod in MODULES)
    # These are type checks on the compiled constants, without extra inputs or proof assumptions.
    targets = """set_option autoImplicit false
namespace ExactFlickerTheorem.Research.TwinGrowthAndResonanceLocks
open TwinInductiveFqFloor TwinWakeAndBitmapRuns TwinOneStepFourChannelCRT
#print MergePartition
#check @gain_superadditive
#check @deltaSup_expansion
#check @meanGain_superadditivity_surplus
#check @energy_surplus_identity
#check @energy_growth_of_nondecreasing_merge_partition
#check @oneStep_of_merge_partition_three_bounds
#check @ch2_bilateral_resonant_inner_sum_ge_twinArcA
#check @ch3_merged_gap_ge_twinArcA_add_two
#check @generated_ch3_gap
#check @mean_shift_surplus_square
#print UnchangedFibers
#check @ch0_bulk_decomposition
#print GeometricGain
#check @ch1_three_gap_with_correction
#check @ch0_bulk_sub_gammaNat_and_ch1_three_gap_identity
#check @negative_lag_strictly_lowers_bulk
#check @zoneRPos_le_exp_markov_pure_rat
#check @tail_of_rat_cutoff
#print TailPayment
#check @oneStep_with_payment
#print PositiveRows
#print WakeEvolution
#print WindowReadout
#print BasePass
#check @twins_of_positive_rows
"""
    localcheck = """end ExactFlickerTheorem.Research.TwinGrowthAndResonanceLocks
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
    targets += "".join("#check @" + name + "\n" for name in decls)
    types = run(stdin, work, env, imports+targets+localcheck).strip()
    if strict:
        (HERE / "compiled_signatures.txt").write_text(types + "\n")
    else:
        assert (HERE/"compiled_signatures.txt").read_text().split("Direct logic audit")[0] == types.split("Direct logic audit")[0]
    log.append(types.splitlines()[-1])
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
            log = verify(Path(folder), env, True)
            log.extend(replays.result())
        run([sys.executable, "-B", HERE / "audit_crystal.py"], HERE, env)
    with TemporaryDirectory(dir=base) as folder:
        env["TMPDIR"] = folder
        stock = verify(Path(folder), env, False)
        assert stock[-1] in log
        (HERE / "stock_comparison.txt").write_text("\n".join(stock) + "\n")
        log.append("Production signature and axiom comparison PASS for all 60 named declarations")
        log.extend(line for line in stock if line.startswith("Production RH module paths"))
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

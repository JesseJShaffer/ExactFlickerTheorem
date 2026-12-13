"""Rebuild the requested checkpoint in private scratch storage under this lab."""
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
from fractions import Fraction as Q
import argparse
import json
import os
import re
import shutil
import sqlite3
import subprocess
import sys

HERE = Path(__file__).resolve().parent
EFT = HERE.parents[1]
WORKSPACE = EFT.parent
DAG = WORKSPACE / "CrystalCaverns/TheoremCrystal/eft_dag.py"
LIB = Path.home() / "VirtualFiles/Lake/NewMagik"
TOOL = "leanprover/lean4:v4.36.0-rc1"
NS = "ExactFlickerTheorem.Research.FLogPLogGLogCurves."
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
DENY = re.compile(r"\b(sorry|admit|omega|decide|native_decide|bv_decide|lia|axiom|unsafe|maxRecDepth|maxHeartbeats|noncomputable)\b")
DECL = re.compile(r"^(theorem|def|structure|lemma|abbrev|instance)\s+([\w.]+)", re.M)
M1 = ["RulerCuts", "RulerSandwich"]
M2 = M1 + ["RationalPatch", "RungContinuity", "CurveConcavity", "CurvePincer", "ReciprocalRungs"]
M3 = M2 + ["StageRulers", "HeadScales", "ExtremisScales"]
BRIDGE = "AnalyticCurveBridge"


def sha(path):
    return sha256(path.read_bytes()).hexdigest()


def shelf():
    return {p.name: sha(p) for p in sorted((WORKSPACE / "EFT_Precomputed_Space/theorem_crystal").glob("*.sqlite"))}


def run(args, work, env, source=None):
    proc = subprocess.run(args, cwd=work, input=source, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError(proc.stdout)
    return proc.stdout.strip()


def prepare(work, mods):
    dest = work / ".lake/build/lib/lean"
    dest.mkdir(parents=True)
    for base in [LIB / "build/lib/lean", *sorted((LIB / "packages").glob("*/.lake/build/lib/lean"))]:
        for file in base.iterdir():
            assert file.name.split(".")[0] not in mods
            link = dest / file.name
            if not link.is_symlink() and not link.exists():
                link.symlink_to(file)
    # Only a temporary Lean DSL package, without a TOML manifest or library changes.
    roots = ", ".join(chr(96) + m for m in mods)
    (work / "lakefile.lean").write_text(
        "import Lake\nopen Lake DSL\npackage curves\nlean_lib CurveCheckpoint where\n  roots := #[" + roots + "]\n")
    decls, hashes = [], {}
    for m in mods:
        src = HERE / (m + ".lean")
        code = src.read_text()
        assert len(code.splitlines()) < 250 and not DENY.search(code), m
        assert re.findall(r"(?m)^\s*set_option[^\n]*", code.strip().replace("\n\n", "\n")) == [
            "set_option autoImplicit false"], m
        assert not re.search(r"\b(?:partial|opaque|extern|implemented_by|Classical\.choice)\b", code)
        if m != BRIDGE:
            assert not re.search(r"[ℝℂ]|RiemannHypothesis|AnalyticCurveBridge|\bReal\.|\bComplex\.", code), m
        hashes[m] = sha(src)
        decls.extend(NS + n for _, n in DECL.findall(code))
        shutil.copyfile(src, work / src.name)
    return dest, decls, hashes


def prove(work, env, mods, log):
    dest, decls, hashes = prepare(work, mods)
    if BRIDGE in mods:
        log.append("Real and complex interface isolated in " + BRIDGE)
    log.append(run(["lean", "--version"], work, env))
    print(run(["lake", "build", "CurveCheckpoint", "--wfail"], work, env), flush=True)
    log.append("Private Lake build --wfail PASS")
    env["LEAN_PATH"] = str(dest)
    if "ExtremisScales" in mods:
        run(["lean", "-DwarningAsError=true", "--stdin"], work, env, """
import ExtremisScales
open Lean
run_elab do
  let env ← getEnv
  for name in [`Real, `Complex, `Real.log,
      `ExactFlickerTheorem.RiemannHypothesis.Research.Crescent085PencilBeltramiHNFAndFLogBooleBridge.glogReal] do
    if env.contains name then throwError m!"unexpected analytic dependency {name}"
""")
        log.append("Pure entry ExtremisScales transitive environment excludes Real, Complex, Real.log, glogReal")
    for m in mods:
        run(["leanchecker", m], work, env)
        olean = dest / (m + ".olean")
        assert not olean.is_symlink()
        lines = len((work / (m + ".lean")).read_text().splitlines())
        log.append(f"{m}  {lines} lines  leanchecker PASS\n  source {hashes[m]}\n  olean  {sha(olean)}")
        print(m, "leanchecker PASS", flush=True)
    imports = "".join(f"import {m}\n" for m in mods)
    report = run(["lean", "-DwarningAsError=true", "--stdin"], work, env, imports +
                 "".join("#print axioms " + name + "\n" for name in decls))
    facts = re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", report)
    assert len(facts) == len(decls) and {n for n, _ in facts} == set(decls), report
    assert all(set(re.findall(r"[\w.]+", s)) <= ALLOWED for _, s in facts)
    log += [f"{len(facts)} named declarations checked against the standard foundations", report]
    print(log[-2], flush=True)
    return hashes


def paired_checks(work, env, log):
    import probe_curves as probe
    outputs = [work / f"test_{i}.json" for i in (1, 2)]
    for out in outputs:
        run([sys.executable, "-B", HERE / "probe_curves.py", out], work, env)
    assert outputs[0].read_bytes() == outputs[1].read_bytes()
    info = json.loads(outputs[0].read_text())
    assert info["all_checks_ok"]
    log.append(f"Two identical exact-Fraction receipts  {sha(outputs[0])}")
    # Check the archived result independently. No archive dependency in the library.
    newton = EFT / "research/CleanRoom_EFTNativeWaveClosure/NewtonFactorialShell.lean"
    shutil.copyfile(newton, work / newton.name)
    run(["lean", "-DwarningAsError=true", "-o",
         Path(env["LEAN_PATH"]) / "NewtonFactorialShell.olean", newton.name], work, env)
    src = """
import ReciprocalRungs
import NewtonFactorialShell
import Goldbach.Research.PairedContinuation.DiscreteAbelAndPincerCalculus
import FlickerWaveform.PrimeFlicker_Definitions
open ExactFlickerTheorem.Research.FLogPLogGLogCurves
open ExactFlickerTheorem.Research.CleanRoom.EFTNativeWaveClosure
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open GCircuitDiodeAndRationalWeierstrassBridge
open DiscreteAbelAndPincerCalculus
open ExactFlickerTheorem.FlickerWaveform.PrimeFlicker_Definitions
open ExactFlickerTheorem.Topologies.EuclideanFractionSignatures

example {N : ℕ} (hn : 0 < N) (k : ℕ) :
    ∃ h : 0 < flog N,
     memPincerQ (expUnitPartial (flog N + k)) (eulerTailPincer (expPartialNum (flog N)) (flog N) h) ∧
     pincerWidthQ (eulerTailPincer (expPartialNum (flog N)) (flog N) h) < 2 / (N:ℚ) := by
  obtain ⟨h, _, _, _, _, _⟩ := native_euler_rung_resolution hn (expPartialNum (flog N))
  obtain ⟨_, _, _, _, hu⟩ := euler_curve_pincer hn (expPartialNum (flog N))
  exact ⟨h, expUnitPartial_mem_eulerTailPincer h k, hu⟩

def parts (q : ℚ) : List ℤ := [q.num, q.den]
#eval IO.println (toString ((List.range' 2 12).map fun (i : ℕ) =>
    let x := (i:ℚ)/2
    [fLogQ x, pLogQ x, sqFlogQ x, sqPlogQ x, gLogQ i].map parts))
#eval IO.println (toString ((List.range 7).map pexp))
#eval IO.println (toString ((List.range 4).map (fun e => wavesetExactSelector 210 13 e 1 128)))
#eval IO.println (toString ((List.range' 1 7).map (fun k =>
    (List.range' 2 20).map fun x => invFlickerZ x (k+1))))
#eval IO.println (toString ((List.range' 1 10).map fun i =>
    let x := (Nat.factorial i : ℚ) + 1/3
    [chart factorialRuler i x, chartSlope factorialRuler i x].map parts))
"""
    strings = run(["lean", "-DwarningAsError=true", "--stdin"], work, env, src).splitlines()
    rows, widths, hits, flags, charts = map(json.loads, strings)
    rulers, _ = probe.marks(15)
    assert len(rows) == 12 and len(charts) == 10
    for i, row in enumerate(rows, 2):
        expected = [probe.at(ruler, Q(i, 2))[2] for ruler in rulers]
        expected.append(Q(1, rulers[0][i])-1)
        assert [Q(*pair) for pair in row] == expected
        for f, p in [(expected[0], expected[1]), (expected[2], expected[3])]:
            parallax = 1/(1+p) - 1/(1+f)
            assert 0 < parallax < 1 and parallax == (f-p)/((1+p)*(1+f))
    log.append("Paired rational parallax 24 curve pairs PASS")
    assert widths == rulers[1][:7]
    assert hits == info["address_check"]["selectors_0_to_3"]
    assert flags == [[1-probe.pulse(x,d) for x in range(2,22)] for d in range(2,9)]
    for i, row in enumerate(charts, 1):
        lo, hi, stop = rulers[0][i:i+3]
        w, a, b = probe.patch(lo, hi, stop)
        t = Q(1,3)
        v = w-t
        den = a*t + b*v
        expected = probe.at(rulers[0], lo+t)[2]
        slope = Q(1,w) + a*b*(b*v*v-a*t*t)/(den*den)
        assert [Q(*pair) for pair in row] == [expected, slope]
    log += [f"Archived Newton pincer and all finite Euler partials checked in isolation  {sha(newton)}",
            "Lean/Fraction 60 curve reads, 10 value/slope pairs, 7 primorials, 4 exact selectors, 140 inverse pulses PASS"]
    shutil.copyfile(outputs[0], HERE / "receipt_curves.json")
    audit = EFT / "Tracking/Build_Audits/audit_nff_research_lab.py"
    result = json.loads(run([sys.executable, "-B", audit, ".", "--mode", "eft", "--require-receipt", "--json"], HERE, env))
    assert result["passed"] and result["violation_count"] == 0
    log.append("EFT Python and receipt audit PASS  0 violations")
    print("\n".join(log[-4:]), flush=True)


def crystal(work, env, hashes, log):
    db = work / "scratch.sqlite"
    run([sys.executable, "-B", DAG.with_name("build_crystal.py"), "--preset", "eft",
         "--no-ro", "--db", db, "--portable", work / "scratch.json.gz"], work, env)
    cmd = [sys.executable, "-B", DAG, "--db", db, "--json"]
    report = json.loads(run([*cmd, "drift-check", HERE.name], work, env))
    print(report, flush=True)
    assert report["modules"] >= len(hashes)
    if BRIDGE in hashes:
        assert report["modules"] == len(hashes)
    assert not any(report[k] for k in ["forbidden_tokens", "tombstoned_modules", "rc_quarantined_modules"])
    log.append("Local scratch eft_dag.py drift-check " + HERE.name + "\n" + json.dumps(report, indent=2))
    with sqlite3.connect(db.as_uri() + "?mode=ro&immutable=1", uri=True) as conn:
        rows = conn.execute("SELECT import_path, abs_path, sha256, corpus FROM lean_modules "
                            "WHERE rel_path LIKE ? ORDER BY import_path",
                            (str(HERE.relative_to(EFT)) + "/%",)).fetchall()
        for imp, path, digest, corpus in rows:
            name = Path(path).stem
            if name not in hashes:
                continue
            assert hashes[name] == digest == sha(Path(path))
            info = json.loads(run([*cmd, "cutset", imp, "--corpus", corpus], work, env))
            assert not info["unused_direct_imports"], (name, info["unused_direct_imports"])
            log.append(f"{name}  source matched  unused direct imports 0")
        assert set(hashes) <= {Path(r[1]).stem for r in rows}


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions")
    ap = argparse.ArgumentParser()
    ap.add_argument("milestone", type=int, choices=(1, 2, 3, 4))
    milestone = ap.parse_args().milestone
    mods = [M1, M2, M3, M3 + [BRIDGE]][milestone-1]
    if milestone == 4:
        assert set(mods) == {p.stem for p in HERE.glob("*.lean")}
    scratch = HERE / ".work/.lake"
    scratch.mkdir(parents=True, exist_ok=True)
    before = shelf()
    env = dict(os.environ, ELAN_TOOLCHAIN=TOOL, PYTHONDONTWRITEBYTECODE="1")
    env.pop("LEAN_PATH", None)
    log = []
    with TemporaryDirectory(dir=scratch) as tmp:
        work = Path(tmp)
        env["TMPDIR"] = tmp
        hashes = prove(work, env, mods, log)
        if milestone >= 3:
            import check_interfaces as tests
            tests.check_jh(work, env, run, log)
            info = tests.test_banks(work, env, run, log)
            data = json.dumps(info, sort_keys=True, indent=2) + "\n"
            assert data == json.dumps(tests.test_banks(work, env, run, []), sort_keys=True, indent=2) + "\n"
            receipt = HERE / "receipt_interfaces.json"
            receipt.write_text(data)
            log.append(f"Two identical interface receipts  {sha(receipt)}")
        if milestone >= 2:
            paired_checks(work, env, log)
        crystal(work, env, hashes, log)
    assert before == shelf()
    log.append(f"Unchanged shelf hashes {len(before)} / {len(before)}")
    (HERE / f"verification_M{milestone}.txt").write_text("\n".join(log) + "\n")
    print("Milestone", milestone, "PASS")


if __name__ == "__main__":
    main()

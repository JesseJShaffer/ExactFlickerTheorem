"""Clean-room build with precompiled EFT roots, kernel checks and executable controls."""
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
TOOLCHAIN = os.getenv("GB_TOOLCHAIN", "leanprover/lean4:v4.36.0-rc1")
NS = "ExactFlickerTheorem.Research.GoldbachCovariant163"
MODULES = ("LiftedPeriodDecoupling", "SignedPairFactorCancellation",
           "OversizedPrimeDamping", "CovariantPairExcessCapstone")
SEALED = {"GoldbachPronicPairBudget": ("PronicRungBracket", "ExtremisPairBudget",
          "ResidueAverageDecoupling", "GoldbachPronicPairBudgetCapstone"),
          "FLogPLogGLogCurves": ("RulerCuts", "RulerSandwich", "RationalPatch", "ReciprocalRungs",
          "RungContinuity", "CurveConcavity", "CurvePincer", "StageRulers", "HeadScales", "ExtremisScales")}
DECL = re.compile(r"^(theorem|lemma|def|abbrev|instance|structure|inductive)\s+([\w.]+)", re.M)
BAN = re.compile(r"ℝ|ℂ|\b(sorry|admit|omega|decide|native_decide|bv_decide|lia|overrides|axiom|unsafe|"
                 r"maxRecDepth|maxHeartbeats|Real|Complex|ZMod|HeadRough|P_B|noncomputable|partial|opaque|extern)\b")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def run(args, work, env, source=None):
    result = subprocess.run(args, cwd=work, env=env, input=source, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout.strip()


def replay(work, env):
    outputs = [work / "first.json", work / "second.json"]
    for out in outputs:
        run([sys.executable, "-B", HERE / "verify_covariant_163.py", out], work, env)
    assert outputs[0].read_bytes() == outputs[1].read_bytes()
    shutil.copyfile(outputs[0], HERE / "receipt_covariant_163.json")
    return ["Byte-identical replays " + digest(outputs[0]), "Evaluator " +
            digest(HERE / "verify_covariant_163.py")]


def controls(work, env, imports):
    data = json.loads((HERE / "receipt_covariant_163.json").read_text())
    expected = list(data["controls"])
    source = imports + """open ExactFlickerTheorem.Research.GoldbachCovariant163
open ExactFlickerTheorem.Research.GoldbachPronicPairBudget
open ExactFlickerTheorem.Goldbach.Research.PairedContinuation
open GoldbachExtremisWeightedGramCSAndSignedOMCBridge
open GoldbachExtremisSliverZone2AndClampedOverlapBridge
open ExactFlickerTheorem.LimitsAndBounds.PrimeGaps.LiftedQuotientGeodesAndT5Recurrence
open ExactFlickerTheorem.FlickerWaveform.PrefixCoset_Definition
open BilateralM3CompulsoryOverlapDisjointSemiprimeAndBonferroniBridge
def ratList (vals : List ℚ) : List ℤ := vals.flatMap (fun v => [v.num, ↑v.den])
def covariantCheck (E : ℕ) : List ℤ :=
  let S := extremisCarrierV E
  let Q := extremisLateUnshieldedBank E
  let D := (extremisDivisorHits E).card
  let h := ∑ q ∈ Q, pronicRead q
  [(E:ℤ), ↑S.card, ↑Q.card, ↑D] ++ ratList [actualMass E, armFirstMoment S E Q, pronicExcess E,
    covariantCeilingRat S.card D Q h, budgetAt S E Q D h]
def readMillion (E : ℕ) : List ℤ :=
  let C := icbrtNat E
  let S := (Finset.Ico 7 ((nextPrimeAbove C)^2)).filter fun x =>
    2 ≤ E-x ∧ bilatHeadRough C x ∧ bilatHeadRough C (E-x)
  let late := genTailBank E C
  let Q := late.filter fun q => ¬ (q ∣ E)
  let D := (upperCompositeHits S E (late.filter fun q => q ∣ E)).card
  let h := ∑ q ∈ Q, pronicRead q
  [(E:ℤ), ↑S.card, ↑Q.card, ↑D] ++ ratList [pairMassRat S E Q, armFirstMoment S E Q,
    covariantExcessRat S E Q, covariantCeilingRat S.card D Q h, budgetAt S E Q D h]
example (E : ℕ) : readMillion E = covariantCheck E := rfl
def readPeriod (E W q a t : ℕ) : List ℕ :=
  let f := fun U => windowSum (liftedRead W q (E%q) U) a (t*(q*W))
  [f (Finset.range W), f (rightSlots W E), f (bilateralPrefixCoset W E)]
"""
    direct = source[source.index("def covariantCheck"):source.index("def readMillion")]
    direct = direct.replace("covariantCheck","directCheck").replace("  let h := ∑ q ∈ Q, pronicRead q\n","")
    direct = direct.replace("covariantCeilingRat S.card D Q h, budgetAt S E Q D h",
                            "pronicCeiling E, pronicPairBudgetRat E")
    calls = [f"#eval covariantCheck {row[0]}" for row in expected]
    calls += ["#eval directCheck 56", "#eval directCheck 70"]
    expected.extend(expected[:2])
    # Share the two expensive finite sets. The Lean example checks equality by reduction.
    shared = data["same_rung"]["common"]
    for r in data["same_rung"]["tests"]:
        calls.append(f"#eval readMillion {r['E']}")
        expected.append([r["E"],shared["S"],len(shared["Q"]),shared["D"],
                         r["mass"],1,r["moment"],1,r["excess"],1,
                         *map(int,shared["ceiling"].split("/")),*map(int,r["budget"].split("/"))])
    for i in (0, 1, 2, 7):
        d = data["periods"][i]
        e,w,q,a = (d[k] for k in ("E","W_k","q","anchor_a"))
        calls.append(f"#eval readPeriod {e} {w} {q} {a} 3")
        expected.append([3*w,3*d["phi_W"],3*d["S_W"]])
    calls.append("#eval ratList [stepFactor 3 2,stepFactor 3 6,stepFactor 5 20,stepFactor 5 6]")
    expected.append([0,1,2,1,4,3,8,9])
    for row in data["examples"]:
        terms = " * ".join(f"stepFactor {p} {row['k']}" for p in row["oversized"])
        calls.append(f"#eval ratList [{terms}]")
        expected.append(list(map(int,row["product"].split("/"))))
    result = run(["lean", "-DwarningAsError=true", "--stdin"], work, env,
                 source + direct + "\n".join(calls) + "\n")
    actual = json.loads("[" + re.sub(r"\]\s*\[", "],[", result) + "]")
    assert actual == expected, (actual, expected)
    return [f"{len(expected)} exact Lean vs Python controls. Targets, direct pronic, periods, gates and products.",
            data["control_order"], result]


def verify(work, env, replays):
    dest = work / ".lake/build/lib/lean"
    dest.mkdir(parents=True)
    for root in [LIB / "build/lib/lean", *sorted((LIB / "packages").glob("*/.lake/build/lib/lean"))]:
        for src in root.iterdir():
            assert src.name.split(".")[0] not in MODULES
            link = dest / src.name
            if not link.exists() and not link.is_symlink():
                link.symlink_to(src)
    sealed = {m: HERE.parent / lab / (m + ".lean") for lab, names in SEALED.items() for m in names}
    for m, path in sealed.items():
        assert not (dest / (m + ".olean")).exists()
        shutil.copyfile(path, work / path.name)
    roots = ", ".join(chr(96) + m for m in [*sealed, *MODULES])
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage goldbachcovariant163\n"
                                        "lean_lib CovariantLab where\n  roots := #[" + roots + "]\n")
    decls, kinds = [], Counter()
    for mod in MODULES:
        path = HERE / (mod + ".lean")
        src = path.read_text()
        assert len(src.splitlines()) < 230 and not BAN.search(src), mod
        assert re.findall(r"(?m)^set_option.*$", src) == ["set_option autoImplicit false"]
        for kind, name in DECL.findall(src):
            decls.append(NS + "." + name)
            kinds[kind] += 1
        shutil.copyfile(path, work / path.name)
    log = [run(["lean", "--version"], work, env), str(dict(kinds))]
    print(run(["lake", "build", "CovariantLab", "--wfail"], work, env)[-320:], flush=True)
    log.append("Private Lake build --wfail PASS")
    for m, path in sealed.items():
        assert digest(path) == digest(work / path.name)
        log.append(f"Sealed input {m} {digest(path)}")
    env["LEAN_PATH"] = str(dest)

    def check(mod):
        run(["leanchecker", mod], work, env)
        file = work / (mod + ".lean")
        artifact = dest / (mod + ".olean")
        assert artifact.is_file() and not artifact.is_symlink()
        print(mod, "leanchecker PASS", flush=True)
        return (f"{mod} {len(file.read_text().splitlines())} lines  leanchecker PASS\n"
                f" source {digest(file)}\n olean {artifact.stat().st_size} bytes {digest(artifact)}")

    with ThreadPoolExecutor(max_workers=3) as pool:
        log.extend(pool.map(check, MODULES))
    imports = "".join(f"import {mod}\n" for mod in MODULES)
    code = imports + """
open Lean
run_elab do
  for nm in [`Real, `Complex, `Real.log] do
    if (← getEnv).contains nm then throwError m!"unexpected dependency {nm}"
"""
    result = run(["lean", "-DwarningAsError=true", "--stdin"], work, env,
                 code + "".join("#print axioms " + d + "\n" for d in decls))
    facts = re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", result)
    assert len(facts) == len(decls) and set(decls) == {n for n, _ in facts}, result
    assert all(set(re.findall(r"[\w.]+", names)) <= ALLOWED for _, names in facts)
    log += ["No Real, Complex or Real.log in the imported environment",
            f"{len(facts)} named declarations audited against {sorted(ALLOWED)}", result]
    graph = imports + """
open Lean
run_elab do
  let env ← getEnv
  let mut todo : List Name := [""" + ", ".join(chr(96) + d for d in decls) + """]
  let mut visited : NameSet := {}
  while !todo.isEmpty do
    let n := todo.head!
    todo := todo.tail!
    if visited.contains n then continue
    visited := visited.insert n
    if let some ci := env.find? n then
      if n.getRoot == `ZMod then throwError m!"dependency {n}"
      todo := ci.getUsedConstantsAsSet.toList ++ todo
  logInfo m!"Traversed {visited.size} reachable constants. No ZMod dependency."
"""
    log.append(run(["lean", "-DwarningAsError=true", "--stdin"], work, env, graph))
    print(log[-1], "Axiom audit PASS", flush=True)
    replays.result()
    log.extend(controls(work, env, imports))
    return log


def main():
    assert __debug__ and {p.stem for p in HERE.glob("*.lean")} == set(MODULES)
    env = dict(os.environ, ELAN_TOOLCHAIN=TOOLCHAIN, PYTHONDONTWRITEBYTECODE="1")
    env.pop("LEAN_PATH", None)
    base = HERE / ".work/.lake"
    base.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(dir=base) as folder:
        env["TMPDIR"] = folder
        work = Path(folder)
        with ThreadPoolExecutor(max_workers=2) as pool:
            replays = pool.submit(replay, work, env)
            checks = pool.submit(verify, work, env, replays)
            log = replays.result()
            print(log[0], flush=True)
            log.extend(checks.result())
        if "--with-crystal" in sys.argv:
            run([sys.executable, "-B", HERE / "audit_crystal.py"], HERE, env)
        report = json.loads((HERE / "crystal_audit.txt").read_text())
        for mod in MODULES:
            assert report["cutsets"][mod]["sha256"] == digest(HERE / (mod + ".lean"))
        eft = run([sys.executable, "-B", EFT / "Tracking/Build_Audits/audit_nff_research_lab.py",
                   ".", "--mode", "eft", "--require-receipt", "--json"], HERE, env)
        assert json.loads(eft)["passed"] and not json.loads(eft)["violation_count"]
        log.append(eft)
    log.append(run(["sha256sum", "-c", "crystal_masters.sha256"], HERE, env))
    (HERE / "kernel_audit.txt").write_text("\n".join(log) + "\n")
    print("Kernel, executable controls, Crystal hashes and EFT audit PASS")


if __name__ == "__main__":
    main()

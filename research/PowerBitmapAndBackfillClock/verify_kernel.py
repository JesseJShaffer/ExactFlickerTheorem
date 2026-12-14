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
TOOLCHAIN = os.getenv("PB_TOOLCHAIN", "leanprover/lean4:v4.36.0-rc1")
NS = "ExactFlickerTheorem.Research.PowerBitmapAndBackfillClock"
MODULES = ("StaticValuationBitmap", "TwoHandSpeciesClock", "PowerStretchBackfill", "BitmapClockSynthesis")
SEALED = {"FLogPLogGLogCurves": ("RulerCuts", "StageRulers"),
          "CubicRSCTrapezoidGrammar": ("OperationalBlockSums", "NestingDollRSC",
                                       "TrapezoidFactorBijection", "CubeRootHeadTailSplit")}
DECL = re.compile(r"^(theorem|lemma|def|abbrev|instance|structure|inductive)\s+([\w.]+)", re.M)
BAN = re.compile(r"ℝ|ℂ|\b(sorry|admit|omega|decide|native_decide|bv_decide|lia|axiom|unsafe|"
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
        run([sys.executable, "-B", HERE / "verify_bitmap_clock.py", out], work, env)
    assert outputs[0].read_bytes() == outputs[1].read_bytes()
    shutil.copyfile(outputs[0], HERE / "receipt_bitmap_clock.json")
    return ["Byte-identical replays " + digest(outputs[0]), "Evaluator " +
            digest(HERE / "verify_bitmap_clock.py")]


def controls(work, env, imports):
    code = [imports, "open " + NS]
    code += ["open ExactFlickerTheorem.Topologies.Domains.ExactExponentDomains_PrimeEx",
             "open ExactFlickerTheorem.ExactSpecies.RSC_canonicalDefinitions",
             "open ExactFlickerTheorem.ExactSpecies.PrimeEX.PrimeExDefinitions"]
    data = json.loads((HERE / "receipt_bitmap_clock.json").read_text())
    expected = []
    for row in [data["EFT_OFF"], *data["EFT_ON"]]:
        for a in row["sample"]:
            code.append(f"#eval [eDepthExec {a['x']} 2, visibleDepthExec {a['x']} 2 {row['A']}]")
            expected.append([a["full"], a["visible"]])
    for x, values in data["clock_samples"].items():
        code.append(f"#eval let I := indexedRSC5Of {x}; let C := speciesClock {x}; "
                    "[C.1, C.2, I.k, I.j, I.ell, I.s, I.B]")
        expected.append(values)
    for k in (2, 3, 4):
        for j in range(1, k):
            for selector in ("pulseLayer", "backfillLayer"):
                code.append(f"#eval ({selector} 2 {k} {j}).sort (· ≤ ·)")
                expected.append(data["z2"][str(k)][str(j)])
    result = run(["lean", "-DwarningAsError=true", "--stdin"], work, env, "\n".join(code) + "\n")
    actual = json.loads("[" + re.sub(r"\]\s*\[", "],[", result) + "]")
    assert actual == expected, (actual, expected)
    return ["Lean/Python bitmap and indexed clocks plus exact z=2 layer lists",
            result]


def verify(work, env):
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
    (work / "lakefile.lean").write_text("import Lake\nopen Lake DSL\npackage powerbitmapclock\n"
                                        "lean_lib ClockLab where\n  roots := #[" + roots + "]\n")
    decls, kinds = [], Counter()
    for mod in MODULES:
        path = HERE / (mod + ".lean")
        src = path.read_text()
        assert len(src.splitlines()) < 220 and not BAN.search(src), mod
        assert re.findall(r"(?m)^set_option.*$", src) == ["set_option autoImplicit false"]
        for kind, name in DECL.findall(src):
            decls.append(NS + "." + name)
            kinds[kind] += 1
        shutil.copyfile(path, work / path.name)
    log = [run(["lean", "--version"], work, env), str(dict(kinds))]
    print(run(["lake", "build", "ClockLab", "--wfail"], work, env)[-320:], flush=True)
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
        log = replay(work, env)
        print(log[0], flush=True)
        log.extend(verify(work, env))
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

#!/usr/bin/env python3
"""Rebuild the local checkpoint using the installed EFT library. No kernel writes."""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory
import tomllib

import probe_native_wave_turnover as probe
from verify_wide import verify_wide


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
LIB = Path(os.environ.get("EFT_LAKE", Path.home() / "VirtualFiles/Lake/NewMagik"))
TOOLCHAIN = os.environ.get("JH_TOOLCHAIN", "leanprover/lean4:v4.36.0-rc1")
NS = "ExactFlickerTheorem.Research.FirstWave"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
BANNED = re.compile(r"\b(sorry|admit|omega|decide|native_decide|bv_decide|lia|axiom|unsafe|maxRecDepth|maxHeartbeats)\b")
DECL = re.compile(r"^(theorem|def|instance|abbrev|structure|lemma)\s+([\w.]+)", re.M)
TARGETS = tomllib.loads((HERE / "lakefile.toml").read_text())["lean_lib"][0]["roots"]


def command(args, work, env, source=None):
    p = subprocess.run(args, cwd=work, env=env, input=source, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode:
        raise RuntimeError(p.stdout)
    return p.stdout.strip()


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def prepare(work):
    # Lake sees a private package and precompiled external import roots.
    dest = work / ".lake/build/lib/lean"
    dest.mkdir(parents=True)
    external = [LIB / "build/lib/lean", *sorted((LIB / "packages").glob("*/.lake/build/lib/lean"))]
    for src in external:
        for p in src.iterdir():
            if p.name.split(".")[0] in TARGETS:
                raise RuntimeError("Source name collision with installed library")
            link = dest / p.name
            if not link.exists() and not link.is_symlink():
                link.symlink_to(p)
    shutil.copyfile(HERE / "lakefile.toml", work / "lakefile.toml")
    # Lake can regenerate the local empty manifest in a source-only checkout.
    if (HERE / "lake-manifest.json").exists():
        shutil.copyfile(HERE / "lake-manifest.json", work / "lake-manifest.json")
    assert {p.stem for p in HERE.glob("*.lean")} == set(TARGETS)
    decls, files, imports = [], {}, set()
    for module in TARGETS:
        path = HERE / (module + ".lean")
        code = path.read_text()
        assert len(code.splitlines()) < 200 and not BANNED.search(code), path
        assert "set_option autoImplicit false" in code
        assert "open Classical" not in code and "Classical.propDecidable" not in code
        for imp in re.findall(r"^(?:public )?import (\S+)", code, re.M):
            assert imp in TARGETS or imp.startswith(("Topologies.", "Operations.", "ExactSpecies.",
                "PrimePulseGenerator.", "FlickerWaveform.", "LimitsAndBounds.", "Mathlib.Tactic.")), imp
            assert not re.search("CleanRoom|Phase(Six|6)|ForwardBitmapStepping", imp)
            imports.add(imp)
        names = DECL.findall(code)
        assert names
        decls.extend(names)
        files[module] = (len(code.splitlines()), len(names), digest(path))
        shutil.copyfile(path, work / path.name)
    return dest, files, decls, sorted(imports - set(TARGETS))


def compare_native(work, env, rows_expected):
    # Read all registers from the actual compiled kernel, including both signature orders.
    control = r"""
import JhPlacement
import JhSix
open ExactFlickerTheorem
open ExactSpecies.PrimeEX.DehydratingPrimeEx
open ExactSpecies.RSC_canonicalDefinitions
open FlickerWaveform.PrimeFlicker_Definitions
open FlickerWaveform.PrefixCoset_Definition
open LimitsAndBounds.PrimorialLittleOmegaAndLPFGPFHistoryBounds

def readJ (W A t r : ℕ) : List ℕ :=
  let x := A * t + r
  let z := indexedRSC5Of x
  [W,A,t,r,x,z.k,z.j,z.j0,z.ell,z.c0,z.s,z.B] ++
    (lpfExactSignature x).flatMap (fun row =>
      [row.prime, row.exp, (wavesetExactSelector A row.prime row.exp t r).toNat]) ++
    (gpfExactSignature x).map (fun row => row.prime)

def tileJ (W A : ℕ) (ts : List ℕ) : List (List ℕ) :=
  ts.flatMap fun t => ((List.range A).filter (fun r => bFilterW W r == 1)).map (readJ W A t)

#eval IO.println (toString ((tileJ 6 6 (List.range' 1 20)) ++
  (tileJ 30 30 (List.range' 1 7)) ++ (tileJ 210 210 (List.range' 1 11)) ++
  (tileJ 30 120 [7,8,9,10,36,141]) ++
  ([625,3125,15625] : List ℕ).map (fun x => readJ 6 6 (x/6) (x%6))))
#eval IO.println (toString (([1,2,3,4] : List ℕ).map (korialPrimeProdNat 3)))
"""
    vals, ladder = command(["lean", "-DwarningAsError=true", "--stdin"], work, env, control).splitlines()
    values = json.loads(vals)
    assert json.loads(ladder) == [7, 77, 1001, 17017]
    bank = probe.generated_primes(257)
    assert len(values) == rows_expected
    expected = [(W, A, t, r) for W, A, times in (
        (6, 6, range(1, 21)), (30, 30, range(1, 8)), (210, 210, range(1, 12)),
        (30, 120, (7, 8, 9, 10, 36, 141))) for t in times
                for r in probe.unit_slots(A, probe.prefix(W, bank)[0])]
    expected.extend((6, 6, x//6, x%6) for x in (625, 3125, 15625))
    assert [tuple(row[:4]) for row in values] == expected
    counts = Counter()
    for W, A, t, r, x, *tail in values:
        _, q = probe.prefix(W, bank)
        row = probe.read(A, W, t, r, q, bank, counts)
        fields = [row["indexed"][k] for k in ("k", "j", "j0", "ell", "c0", "s", "B")]
        fields.extend(z for p, e in row["sources"] for z in (p, e, 1))
        fields.extend(p for p, _ in reversed(row["sources"]))
        assert x == row["x"] and tail == fields, (x, fields, tail)
    return len(values), digest_bytes(vals.encode())


def digest_bytes(data):
    return sha256(data).hexdigest()


def verify():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    env = dict(os.environ)
    env.update(ELAN_TOOLCHAIN=TOOLCHAIN, PYTHONDONTWRITEBYTECODE="1")
    env.pop("LEAN_PATH", None)
    with TemporaryDirectory(prefix="jh-proof-") as tmp:
        work = Path(tmp)
        dest, files, declarations, imports = prepare(work)
        out = [command(["lean", "--version"], work, env)]
        print(command(["lake", "-d", str(work), "build", "JhCheckpoint", "--wfail"], work, env), flush=True)
        out.append("Lake JhCheckpoint --wfail PASS")
        env["LEAN_PATH"] = str(dest)
        for mod, (lines, count, source_hash) in files.items():
            command(["leanchecker", mod], work, env)
            artifact = dest / (mod + ".olean")
            assert not artifact.is_symlink() and artifact.stat().st_size < 200 * 1024
            out.append(f"{mod}  {lines} lines  {count} declarations  leanchecker PASS\n"
                       f"  source {source_hash}\n  olean {artifact.stat().st_size} bytes  {digest(artifact)}")
            print(mod, "leanchecker PASS", flush=True)
        names = [NS + "." + name for _, name in declarations]
        src = "".join(f"import {m}\n" for m in TARGETS) + "".join(f"#print axioms {n}\n" for n in names)
        report = command(["lean", "-DwarningAsError=true", "--stdin"], work, env, src)
        outcomes = re.findall(r"'([^']+)' (?:depends on axioms: \[([^]]*)\]|does not depend on any axioms)", report)
        assert len(outcomes) == len(names) and {n for n, _ in outcomes} == set(names), report
        assert all(set(re.findall(r"[\w.]+", s)) <= ALLOWED for _, s in outcomes)
        out.append(f"Audited {len(outcomes)} declarations  {dict(Counter(k for k,_ in declarations))}")
        print(out[-1], flush=True)
        out += verify_wide(command, work, env)
        replay = HERE / "probe_native_wave_turnover.py"
        runs = [work / f"run{i}.json" for i in (1, 2)]
        for path in runs:
            command([sys.executable, "-B", str(replay), str(path)], work, env)
        assert runs[0].read_bytes() == runs[1].read_bytes()
        receipt = HERE / "receipt_native_wave_turnover.json"
        info = json.loads(runs[0].read_text())
        size, row_hash = compare_native(work, env, info["native_operator_receipts"]["indexedRSC5Of"])
        out.extend([f"Kernel register and selector match {size}/{size}   {row_hash}",
                    f"Producer SHA-256 {digest(replay)}", f"Two byte-identical runs  {digest(runs[0])}"])
        shutil.copyfile(runs[0], receipt)
        audit = ROOT / "Tracking/Build_Audits/audit_nff_research_lab.py"
        audited = json.loads(command([sys.executable, "-B", str(audit), ".", "--mode", "eft",
                                      "--require-receipt", "--json"], HERE, env))
        assert audited["passed"] and audited["violation_count"] == 0
        out.append("EFT receipt and source audit PASS  0 violations")
        print("\n".join(out[-4:]), flush=True)
        out += ["Direct external imports", *imports, "Axiom report", report]
        (HERE / "verification.txt").write_text("\n".join(out) + "\n")


if __name__ == "__main__":
    verify()

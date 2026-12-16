"""Rebuild this room alone with promoted imports. All generated files stay in .work."""
from pathlib import Path
from hashlib import sha256
import importlib.util
import sys
import json
import os
import subprocess
import re

HERE = Path(__file__).resolve().parent
WORK = HERE / ".work"
ANALYTIC = set()
sys.dont_write_bytecode = True
src = HERE.parent / "ReciprocalBands/verify_kernel.py"
assert sha256(src.read_bytes()).hexdigest() == "30b3e2fbbeb7978b27924b6610feafdf912e8516d95e9e2c1db29e1afaa11a8c"
spec = importlib.util.spec_from_file_location("kernel_driver", src)
driver = importlib.util.module_from_spec(spec)
spec.loader.exec_module(driver)
WORK.mkdir(exist_ok=True)
driver.HERE, driver.SCRATCH = HERE, WORK
driver.NAMES = tuple(sorted(p.stem for p in HERE.glob("*.lean")))
driver.ANALYTIC = ANALYTIC
driver.ENV.update(LEAN_NUM_THREADS="2", TMPDIR=str(WORK), GIT_OPTIONAL_LOCKS="0")


def custody(final):
    book = (HERE/"crystals-start.sha256").read_text()
    assert book == (driver.SHELF/"SHA256SUMS_v362.txt").read_text()
    files = [driver.SHELF/row.split("  ")[1] for row in book.splitlines()]
    assert len(files) == 7 and all((p.stat().st_mode & 0o777) == 0o444 for p in files)
    hashes = "".join(f"{driver.sha(p)}  {p.name}\n" for p in files)
    assert hashes == book
    if final:
        (HERE/"crystal_final.sha256").write_text(hashes)


def sealed_sources():
    return {}


driver.custody = custody
driver.sealed_sources = sealed_sources


def kernel():
    for m in driver.NAMES:
        body = (HERE / (m+".lean")).read_text()
        assert len(body.splitlines()) < 180 and "private theorem" not in body
        for p in re.findall(r"(?m)^import (\S+)$",body):
            assert p in driver.NAMES or (driver.EFT / (p.replace(".", "/")+".lean")).is_file()
    log = driver.verify()
    log[0] = "GammaCrossing over protected v3.62 imports. " + log[0]
    log[2] = "All direct dependencies in the local room or promoted EFT."
    (HERE/"kernel_audit.txt").write_text("\n".join(log)+"\n")


def audit():
    out = driver.run([sys.executable,"-B", "audit_crystal.py"],HERE, driver.ENV)
    print("Private Crystal PASS",len(out))
    folder = driver.EFT/"Tracking/Build_Audits"
    hygiene = driver.run([sys.executable,"-B",folder/"audit_eft_skeleton_and_hygiene.py",
                          "--strict-mathlib","--audit-research"],driver.EFT,driver.ENV)
    (HERE/"hygiene.txt").write_text(hygiene)
    report = json.loads(driver.run([sys.executable,"-B",folder/"audit_nff_research_lab.py",
                         ".", "--mode", "eft", "--json", "--require-receipt"],HERE,driver.ENV))
    assert report["passed"] and report["violation_count"] == 0, report
    (HERE/"eft_audit.txt").write_text(json.dumps(report,indent=2,sort_keys=True)+"\n")


def replay():
    calls = {}
    for script in sorted(HERE.glob("replay_*.py")):
        def one(seed):
            return subprocess.check_output([sys.executable,"-B",script.name],cwd=HERE,
                env=dict(driver.ENV,PYTHONHASHSEED=str(seed)), timeout=360)
        first = one(0)
        assert first == one(17) and json.loads(first)["all_checks_ok"]
        dest = HERE / (script.stem.replace("replay_", "receipt_")+".json")
        dest.write_bytes(first)
        calls[script.name] = [driver.sha(script),driver.sha(dest),len(first)]
        print(script.name, calls[script.name], flush=True)
    (HERE/"replay_audit.txt").write_text(json.dumps({"seeds":[0,17],
        "byte_identical":True,"runs":calls}, indent=2)+"\n")


if __name__ == "__main__":
    assert __debug__
    driver.custody(False)
    parts = sys.argv[1:] or ["kernel","replay","audit","seal"]
    for part in parts:
        if part == "seal":
            driver.custody(True)
            files = [p for p in sorted(HERE.iterdir()) if p.is_file() and p.name!="SHA256SUMS"]
            (HERE/"SHA256SUMS").write_text("".join(f"{driver.sha(p)}  {p.name}\n" for p in files))
        else:
            {"kernel":kernel, "replay":replay, "audit":audit}[part]()

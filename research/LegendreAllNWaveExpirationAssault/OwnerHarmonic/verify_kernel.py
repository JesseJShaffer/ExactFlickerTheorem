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
ANALYTIC = {p.stem for p in HERE.glob("Analytic*.lean")}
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
    sources = {}
    for family,root in (
        ("HeightLags","381fa39bb4fdd759f1f0b238178529f6460cf8b7fec1ef79be4f6cf7dad78580"),
        ("KorialHeight","a1cfde8cf394b74d1714b0fada88a7f961ee2cddf4f105591a34166709ba0ede"),
        ("OppositeRails","71c70fa795a8ff2d7b56efbc07bda18fd40f435d5759d8f78a4481633470255f"),
        ('StrikeEnergySupply','78a5bbb39c0c15557170603b88cd3e1863712b62f41fc656f0a87cc2cae09a6b'),
        ('ProjectiveGram','74242811b0d27553efb39bd37c93c89d0f935d048bf0acd49968102320350240'),
        ('SparsePressure','009d281811396db71058b37a631be1e2a89c5f6dbc8750356286d531e9624392'),
        ('NormExchange','cfc440c8c15cb66d6881888d9cb1323737ff45169b15e11162a6da892859556e'),
        ("KorialShearInventory/WaveGrid","f8615d4700f26c12a45c38569bbba1d1433cef01c7dbc4b064877d9421e65e4c"),
        ("KorialShearInventory/ReciprocalContactSweep","0a1448eedb9939df420e6b1cbefd95ddc6f0b6da39db6cc9ecfd07271a15ebd2"),
        ("PrimitiveLags","620df71e9eaec8ff1ddf4344b16a27b734c81bb26920d5d266bf15d88cc85d77"),
        ('RailPressure','b3e7e15b528082b0ee3481d3c045a5665e50372bee4b95e6c6c583815e7c1cc1'),
        ('ConicPairs','4d02cc153d0f9be68ab301c07ecdf79437fad4199009fe8bf19a9cbac34aae64'),
        ('ArcSupply','f6b50be51aee1c848fd0475d46afe6d5858df22c0dd4b9025afb5cc51e6dc9c0'),
        ('GammaCrossing','723e7d9de4d9ca55b5b5d054c025b2cb754e6fe46a357612e194d5d1371abdbd'),
        ('GammaReturn','ca54d9e4cc42bfabc4c4d24e882f57fbc5487b751d27448b21bd74bce2f27cfc')):
        folder = HERE.parent/family
        assert driver.sha(folder/"SHA256SUMS")==root
        for entry in (folder/"SHA256SUMS").read_text().splitlines():
            sig,name = entry.split("  ",1)
            path = folder/name
            if path.suffix==".lean":
                assert path.stem not in sources
                sources[path.stem] = (path,sig)
    base = HERE.parent/"StrikeEnergySupply"
    frozen = base/"upstream.txt"
    assert driver.sha(frozen) == "7203d10e113bdfec7d423e19b550ec5c763dcc4fa825bd611e8941f79ec3553e"
    lines = [line.split() for line in frozen.read_text().splitlines()]
    renames = {p.stem: "Goldbach.Research."+room+"."+p.stem
               for room in ("LegendreWaveSurvival","LegendreReciprocalBands","LegendreReciprocalTurnover","LegendreBilateralRead")
               for p in (driver.EFT/"Goldbach/Research"/room).glob("*.lean")}
    temp = WORK/"inherited"
    temp.mkdir(exist_ok=True)
    for digest,src,tag,target in lines:
        prior = HERE.parent/src
        assert driver.sha(prior) == digest
        build = re.sub(r"(?m)^import ([\w.]+)",lambda m: "import "+renames.get(m[1],m[1]),
                       prior.read_text())
        if tag=="promoted":
            promoted = driver.EFT/(target.replace(".","/")+".lean")
            assert promoted.read_text()==build
            continue
        assert tag=="build" and sha256(build.encode()).hexdigest()==target
        path = temp/prior.name
        if not path.exists() or driver.sha(path)!=target:
            path.write_text(build)
        assert path.stem not in sources
        sources[path.stem] = (path,target)
    result = {}
    todo = list(HERE.glob("*.lean"))
    while todo:
        for m in re.findall(r"(?m)^(?:public )?import ([\w.]+)",todo.pop().read_text()):
            if m not in sources or m in result:
                continue
            path,sig=sources[m]
            assert driver.sha(path)==sig and m not in driver.NAMES
            todo.append(path)
            result[m]=path
    return dict(sorted(result.items()))


driver.custody = custody
driver.sealed_sources = sealed_sources


def kernel():
    for m in driver.NAMES:
        body = (HERE / (m+".lean")).read_text()
        assert len(body.splitlines()) < 180 and "private theorem" not in body
        for p in re.findall(r"(?m)^import (\S+)$",body):
            assert p in driver.NAMES or p in driver.sealed_sources() or (driver.EFT / (p.replace(".", "/")+".lean")).is_file()
    assert driver.sealed_sources()
    log = driver.verify()
    log[0] = "OwnerHarmonic over protected v3.62 imports. " + log[0]
    log[2] = f"{len(driver.sealed_sources())} imports from sealed GammaCrossing, GammaReturn, ArcSupply, ConicPairs and related clean rooms validated by manifest."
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
